import Tools.Audit.Batches
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let work := repo / s!"audit-batch-test-{← IO.monoNanosNow}"
  IO.FS.createDirAll work
  let options : GoFormal.Audit.Options := {repo, work, memoryGiB := 8, diskGiB := 1, jobs := 2}
  let ctx ← context options (← manifest options)
  let source := work / "Checked.lean"
  let artifact := work / "Checked.olean"
  IO.FS.writeFile source "import Init\ntheorem checked : 2 + 2 = 4 := by decide\n#print axioms checked\n"
  let batch : ProofBatch := {name := "first", source, artifact, inputs := #[], obligations := 1}
  compileBatches ctx repo #[batch]
  let receipt := work / "logs/proof-batch-first.receipt.json"
  let accepted ← IO.FS.readFile receipt
  compileBatches ctx repo #[batch]
  ensure ((← IO.FS.readFile receipt) == accepted) "A committed proof batch was recomputed"
  IO.FS.writeFile artifact "broken artifact"
  compileBatches ctx repo #[batch]
  ensure ((← IO.FS.readBinFile artifact) != "broken artifact".toUTF8)
    "Corrupted proof evidence was reused"
  let committed ← IO.FS.readFile receipt
  let wrong := work / "Wrong.lean"
  IO.FS.writeFile wrong "import Init\ntheorem wrong : 2 + 2 = 5 := by decide\n"
  let failed ← try
    compileBatches ctx repo #[batch,
      {name := "second", source := wrong, artifact := work / "Wrong.olean",
        inputs := #[], obligations := 1}]
    pure false
    catch _ => pure true
  ensure failed "A false proof batch was accepted"
  ensure ((← IO.FS.readFile receipt) == committed) "A later failure lost an earlier checkpoint"
  let rejected ← jsonFile (work / "logs/proof-batch-second.receipt.json")
  ensure (rejected.getObjValD "accepted" == toJson false) "Failed batch manufactured acceptance"
  IO.println s!"AUDIT_BATCH_TESTS_PASSED; saved proof artifacts={work}"
