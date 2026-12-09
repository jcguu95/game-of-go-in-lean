import Tools.Audit.Config

/-! Use a verified existing Lean distribution when an SDK installation has no
elan launcher. This changes only process launching, not checker definitions or
proof acceptance. The pinned release is still required. -/
namespace GoFormal.Audit.Runtime
open Lean

private def probe (command : String) (args : Array String) : IO String := do
  try
    let result ← IO.Process.output {cmd := command, args}
    return if result.exitCode == 0 then result.stdout.trimAscii.copy else ""
  catch _ => return ""

private def matchesLean (output : String) : Bool :=
  output.startsWith "Lean (version 4.37.0-rc1," &&
    (output.splitOn "0b77e12952ad39077d80d8bd6b66d601f225c321").length > 1

private def elanCommand (selection : IO.Ref (Option Bool)) (cmd : String) (args : Array String) :
    IO (String × Array String) := do
  if cmd != "elan" || args.size < 3 || args[0]! != "run" ||
      args[1]! != "leanprover/lean4:v4.37.0-rc1" ||
      (args[2]! != "lean" && args[2]! != "lake") then return (cmd, args)
  let current ← match ← selection.get with
    | some current => pure current
    | none => do
      let launcher ← probe "elan" #["run", args[1]!, "lean", "--version"]
      let current ← if matchesLean launcher then pure false else do
        let lean ← probe "lean" #["--version"]
        let lake ← probe "lake" #["--version"]
        pure (matchesLean lean && (lake.splitOn "4.37.0-rc1").length > 1)
      selection.set (some current)
      if current then
        IO.println "AUDIT_VERIFIED_CURRENT_LEAN pinned 4.37.0-rc1 SDK; independent proof checks unchanged"
        (← IO.getStdout).flush
      pure current
  return if current then (args[2]!, args.extract 3 args.size) else (cmd, args)

def command (selection : IO.Ref (Option Bool)) (cmd : String) (args : Array String) :
    IO (String × Array String) := do
  if cmd == "env" && args.size ≥ 2 &&
      args[0]! == "MATHLIB_NO_CACHE_ON_UPDATE=1" && args[1]! == "elan" then
    let (inner, rest) ← elanCommand selection "elan" (args.extract 2 args.size)
    return ("env", #[args[0]!, inner] ++ rest)
  elanCommand selection cmd args

end GoFormal.Audit.Runtime
