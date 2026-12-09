import Tools.Audit.Runner
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let work := repo.parent.get! / s!"workspace-byte-race-{← IO.monoNanosNow}"
  IO.FS.createDirAll work
  let temporary := work / "module.olean.tmp"
  let target := work / "module.olean"
  let writer ← IO.asTask do
    for _ in [0:2000] do
      IO.FS.writeFile temporary "1234567890"
      IO.FS.rename temporary target
  for _ in [0:2000] do
    let _ ← workspaceBytes work
    pure ()
  IO.ofExcept writer.get
  ensure ((← workspaceBytes work) == 10) "Workspace byte accounting changed"
  ensure ((← workspaceBytes (work / "missing")) == 0) "Missing temporary path was counted"
  IO.println "AUDIT_WORKSPACE_BYTE_RACE_TEST_PASSED"
