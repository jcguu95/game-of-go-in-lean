import Tools.Audit.Retained

open Lean GoFormal.Audit

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--emit-root", input, source, metadata, mode] =>
      ensure (mode == "native" || mode == "kernel") "Unknown internal decision mode"
      emitRoot input source metadata (mode == "native")
      return 0
    | ["--emit-root", input, source, metadata, mode, size, threshold, winner] =>
      let some size := size.toNat? | throw (IO.userError "Invalid board size")
      let some threshold := threshold.toInt? | throw (IO.userError "Invalid threshold")
      ensure (mode == "native" || mode == "kernel") "Unknown internal decision mode"
      emitRoot input source metadata (mode == "native") size threshold winner
      return 0
    | _ => pure ()
    if args.contains "--help" then
      IO.println "lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw [--plan|--status] [--retained-proof MANIFEST] [--proof-phase leaves|nodes --proof-side black|white --partition-index I --partition-count N --unit-ordinal I] [--workers N --jobs N --batch-units N --proof-store PATH --dataset-dir PATH --input-catalog PATH --fetch-command CMD --fetch-arg ARG --proof-storage retain|temporary --memory-gib N --disk-gib N --hours N --work-dir PATH]"
      return 0
    let options ← parse args
    let pin ← manifest options
    if let some retained := options.retainedProof then
      ensure (options.mode == "full") "Retained proof mode requires a full audit"
      Retained.full options pin retained
      return 0
    if options.mode == "status" then
      IO.println s!"🕒 {← timestamp}  validating retained evidence; hashing large files can take time"
      IO.println (← status options pin).pretty
      return 0
    IO.println "WARNING: COMPLETE GAME AUDIT. Generates certificates and checks the final theorem. Warm-cache 1x1-3x3 audits have passed; 4x4-5x5 full resource requirements remain unmeasured and may be substantial. All generated data stays outside the source repository."
    IO.println (resourcePlan options pin).pretty
    (← IO.getStdout).flush
    if options.mode == "plan" then return 0
    full options pin
    return 0
  catch error =>
    IO.eprintln s!"❌ Audit failed: {error}. No new full proof accepted."
    return 1
