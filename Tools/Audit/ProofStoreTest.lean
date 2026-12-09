import Tools.Audit.Batches
open Lean System GoFormal.Audit

private def prepare (root : FilePath) : IO FilePath := do
  let project := root / "project"
  IO.FS.createDirAll (project / ".lake/build/lib/lean")
  IO.FS.writeFile (project / "lakefile.toml")
    "name = \"portable-proof-fixture\"\n[[lean_lib]]\nname = \"Proof\"\n"
  IO.FS.writeFile (project / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
  IO.FS.writeFile (project / "Proof.lean") "import Init\ntheorem checked : 2 + 2 = 4 := by decide\n"
  IO.FS.writeFile (project / "Other.lean") "import Init\ntheorem other : 3 + 3 = 6 := by decide\n"
  return project

private def makeBatch (project : FilePath) (name : String) : ProofBatch :=
  {name, source := project / (name ++ ".lean"),
    artifact := project / ".lake/build/lib/lean" / (name ++ ".olean"), inputs := #[], obligations := 1}

def main : IO Unit := do
  let repo ← IO.currentDir
  let root := repo.parent.get! / s!"proof-store-test-{← IO.monoNanosNow}"
  let first := root / "machine-a"
  let second := root / "machine-b"
  let projectA ← prepare first
  let projectB ← prepare second
  let store := root / "shared-proof-store"
  let optionsA : GoFormal.Audit.Options :=
    {repo, work := first, workers := 2, jobs := 1, memoryGiB := 8, diskGiB := 1, proofStore := some store}
  let optionsB : GoFormal.Audit.Options :=
    {optionsA with work := second, workers := 1, jobs := 2}
  let ctxA ← context optionsA (← manifest optionsA)
  let ctxB ← context optionsB (← manifest optionsB)
  let batchA := makeBatch projectA "Proof"
  let batchB := makeBatch projectB "Proof"
  let keyA ← ProofStore.key ctxA projectA batchA.source batchA.inputs
  let keyB ← ProofStore.key ctxB projectB batchB.source batchB.inputs
  ensure (keyA == keyB) "Moving workspace or changing worker/thread budget changed proof identity"
  compileBatches ctxA projectA #[batchA, makeBatch projectA "Other"]
  let progress ← jsonFile (first / "batch-progress.json")
  ensure (progress.getObjValD "completed" == toJson (2 : Nat)) "Worker coordinator lost a committed proof"
  compileBatches ctxB projectB #[batchB]
  let receipt := second / "logs/proof-batch-Proof.receipt.json"
  ensure ((← jsonFile receipt).getObjValD "restored_compiled_artifacts" == toJson true)
    "Another workspace did not reuse the compiled proof"
  -- An actual importing Lean compilation must accept the restored declaration.
  let assembly := projectB / "Assembly.lean"
  IO.FS.writeFile assembly "import Proof\ntheorem assembled : 2 + 2 = 4 := checked\n#print axioms assembled\n"
  let toolchain ← asIO (ctxB.pin.getObjValAs? String "lean_toolchain")
  let report ← stage ctxB "import-restored-proof" "elan"
    #["run", toolchain, "lake", "env", "lean", s!"-j{ctxB.options.jobs}", "-o",
      (projectB / ".lake/build/lib/lean/Assembly.olean").toString, assembly.toString]
    projectB #[projectB / ".lake/build/lib/lean/Assembly.olean"] #[batchB.artifact, assembly]
  ensure ((report.splitOn "sorryAx").length == 1) "Restored proof imported a sorry axiom"
  let saved : ProofStore.Receipt ← asIO (fromJson? (← jsonFile (store / (ProofStore.id keyB ++ ".proof.json"))))
  let mainFile := saved.files[0]!.artifact
  IO.FS.writeFile (store / mainFile.name) "damaged shared proof"
  IO.FS.writeFile (second / "proof-cache" / (mainFile.sha256 ++ "-" ++ mainFile.name)) "damaged cache"
  IO.FS.writeFile batchB.artifact "damaged local proof"
  compileBatches ctxB projectB #[batchB]
  ensure ((← jsonFile receipt).getObjValD "restored_compiled_artifacts" != toJson true)
    "Damaged proof artifacts were reused"
  IO.FS.writeFile batchB.source "import Init\ntheorem checked : 2 + 2 = 5 := by decide\n"
  let wrongKey ← ProofStore.key ctxB projectB batchB.source batchB.inputs
  ensure (wrongKey != keyB) "Changed theorem source reused an old identity"
  let failed ← try
    compileBatches ctxB projectB #[batchB]
    pure false
    catch _ => pure true
  ensure failed "A changed false theorem reused the old valid proof"
  IO.println s!"AUDIT_PORTABLE_PROOF_TESTS_PASSED {root}"
