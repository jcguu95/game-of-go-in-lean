import Lake
open Lake DSL System

package «go-formal» where
  version := v!"0.1.0"
  -- The reusable theory uses legacy module headers with modular Mathlib.
  allowNonModules := true
  moreLeanArgs := #["-j4"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

@[default_target]
lean_lib GoFormal where
  roots := #[`GoFormal.GoSemantics, `GoFormal.GameResult, `GoFormal.FiveByFiveResult]
  globs := #[.one `GoFormal.GoSemantics, .one `GoFormal.GameResult,
    .one `GoFormal.FiveByFiveResult]

lean_lib AuditTools where
  roots := #[`Tools.Audit.Main]
  globs := #[.submodules `Tools.Audit]

lean_exe goAudit where
  root := `Tools.Audit.Main

/-- Explicitly audit the named theorem using the Lean controller. Ordinary
builds do not generate certificates. The complete audit has not been run. -/
script audit args do
  if args == ["--help"] then
    IO.println "lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw [--plan|--status] [--jobs N --memory-gib N --disk-gib N --hours N --work-dir PATH]"
    return 0
  let file :: theoremName :: _ := args | do
    IO.eprintln "Expected filename and theorem name. Use lake run audit --help."
    return 2
  unless (file == "GoFormal/OneByOneDraw.lean" && theoremName == "GoFormal.OneByOne.draw") ||
      (file == "GoFormal/FiveByFiveDraw.lean" && theoremName == "GoFormal.FiveByFive.draw") ||
      (file == "GoFormal/TwoByTwoDraw.lean" && theoremName == "GoFormal.TwoByTwo.draw") ||
      (file == "GoFormal/FourByFourDraw.lean" && theoremName == "GoFormal.FourByFour.draw") ||
      (file == "GoFormal/ThreeByThreeDraw.lean" && theoremName == "GoFormal.ThreeByThree.draw") do
    IO.eprintln "No certificate-generation recipe for that file/theorem."
    return 2
  let root := (← getRootPackage).dir
  IO.println "🛠️ Preparing the Lean audit executable; certificates will be generated and checked automatically."
  (← IO.getStdout).flush
  let executable ← runBuild goAudit.fetch
  let child ← IO.Process.spawn {
    cmd := executable.toString,
    args := args.toArray ++ #["--repo-dir", root.toString],
    cwd := some root, stdout := .inherit, stderr := .inherit }
  return ← child.wait
