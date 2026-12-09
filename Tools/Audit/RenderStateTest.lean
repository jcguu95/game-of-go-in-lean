import Tools.Audit.RenderState
open GoFormal GoFormal.Audit

def main : IO Unit := do
  let initial : State 2 2 := State.initial
  let passed := (initial.play? Rules.sanko .pass).getD initial
  let marked : State 2 2 := {initial with prisoners := {black := 3, white := 2}, phase := .finished .noResult, proposal := some {marking := {dead := {(0, 0)}, neutral := {(1, 1)}}, acceptedBlack := true, acceptedWhite := false}}
  let definitions := [
    "(State.initial : State 2 2)",
    "((State.initial : State 2 2).play? Rules.sanko .pass).getD State.initial",
    "({ (State.initial : State 2 2) with prisoners := {black := 3, white := 2}, phase := .finished .noResult, proposal := some {marking := {dead := {(0, 0)}, neutral := {(1, 1)}}, acceptedBlack := true, acceptedWhite := false}} : State 2 2)"]
  let values := [initial, passed, marked]
  let mut source := "import GoFormal.StateEquality\nimport Lean.Elab.Tactic.Decide\nopen GoFormal\n"
  for ((value, expected), i) in (values.zip definitions).zipIdx do
    source := source ++ s!"theorem render_round_trip_{i} : {RenderState.state value} = {expected} := by native_decide\n"
  let repo ← IO.currentDir
  let file := repo / "GoFormal/AuditRenderFixtures.lean"
  IO.FS.writeFile file source
  let result ← IO.Process.output {cmd := "lake", args := #["env", "lean", "-j2", file.toString], cwd := some repo}
  unless result.exitCode == 0 do throw (IO.userError (result.stdout ++ result.stderr))
  IO.println "AUDIT_RENDER_STATE_TESTS_PASSED"
