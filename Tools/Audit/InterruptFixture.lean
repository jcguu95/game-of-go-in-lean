import Tools.Audit.Batches

/-! Used by the OD integration harness, which sends real SIGINT to this
process group after the first proof is committed. No artificial deadline is
configured in the audit; the second invocation resumes the same workspace. -/
open Lean System GoFormal.Audit

def main (args : List String) : IO Unit := do
  let [mode, directory] := args | throw (IO.userError "Expected hold/resume and workspace")
  ensure (mode == "hold" || mode == "resume") "Invalid interrupt fixture mode"
  let repo ← IO.currentDir
  let work := FilePath.mk directory
  IO.FS.createDirAll work
  let options : GoFormal.Audit.Options := {repo, work, memoryGiB := 8, diskGiB := 1, jobs := 2}
  let ctx ← context options (← manifest options)
  let first := work / "First.lean"
  let second := work / "Second.lean"
  IO.FS.writeFile first "import Init\ntheorem first : 2 + 2 = 4 := by decide\n"
  IO.FS.writeFile second ((if mode == "hold" then "import Init\n#eval IO.sleep 60000\n" else "import Init\n") ++
    "theorem second : 3 + 3 = 6 := by decide\n")
  compileBatches ctx repo #[
    {name := "first", source := first, artifact := work / "First.olean", inputs := #[], obligations := 1},
    {name := "second", source := second, artifact := work / "Second.olean", inputs := #[], obligations := 1}]
