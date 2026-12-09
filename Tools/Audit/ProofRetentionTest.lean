import Tools.Audit.ProofRetention
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let work := repo.parent.get! / s!"proof-retention-test-{← IO.monoNanosNow}"
  let project := work / "project"
  let directory := project / ".lake/build/lib/lean/GoFormal"
  IO.FS.createDirAll directory
  for name in #["AuditRoot.olean", "AuditRoot.olean.private", "AuditRoot.olean.server",
    "AuditBlackRange_0_2.olean", "OneByOneDraw.olean", "SquareBoardDraw.olean",
    "GoSemantics.olean", "UnitDagChecker.olean", "AuditRoot.lean"] do
    IO.FS.writeFile (directory / name) "retention fixture"
  let options : GoFormal.Audit.Options := {repo, work, size := 1, targetModule := "OneByOneDraw"}
  let retained ← ProofRetention.apply options project
  ensure (retained.getObjValD "local_retained" == toJson true &&
    retained.getObjValD "local_proof_files" == toJson (6 : Nat)) "Retained mode removed a proof"
  let temporary ← ProofRetention.apply {options with retainOleans := false} project
  ensure (temporary.getObjValD "local_retained" == toJson false) "Temporary mode retained proof artifacts"
  ensure (!(← (directory / "AuditRoot.olean.private").pathExists) &&
    !(← (directory / "OneByOneDraw.olean").pathExists) &&
    (← (directory / "GoSemantics.olean").pathExists) &&
    (← (directory / "UnitDagChecker.olean").pathExists) &&
    (← (directory / "AuditRoot.lean").pathExists))
    "Temporary proof cleanup removed theory/source or kept generated proofs"
  IO.println "AUDIT_PROOF_RETENTION_TESTS_PASSED"
