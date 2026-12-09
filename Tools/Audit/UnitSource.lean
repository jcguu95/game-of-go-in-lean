import Tools.Audit.Config
import Tools.Audit.Emit

/-! Pure text generation keeps Go semantics out of the native audit controller.
The generated Lean child imports and checks the actual game definitions. -/
namespace GoFormal.Audit.UnitSource
open Lean System

private def side (winner : String) : String := if winner == "white" then "White" else "Black"

private def arguments (size : Nat) (threshold : Int) (winner : String) : String :=
  let cut := if winner == "white" then "(fun (_ : Empty) (_ : State " ++ toString size ++ " " ++ toString size ++ ") => false)"
    else s!"(SankoRootCertificate.cutCheck ({threshold}))"
  s!"(Rules.sanko.playoutBackend rfl {size} {size}) .{winner} (Outcome.ThresholdWin .{winner} ({threshold})) {cut} unitEntries"

def rangeFile (output : FilePath) (size : Nat) (threshold : Int) (winner : String)
    (start count : Nat) (native := true) : IO Unit := do
  let player := side winner
  let decision := if native then "native_decide" else "decide +kernel"
  IO.FS.writeFile output s!"import GoFormal.Audit{player}Units\nnamespace GoFormal.ImportedRoots.{player}.Range_{start}_{count}\nopen GameSpec.UnitDagChecker\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\ntheorem checked : checkRange {arguments size threshold winner} {start} {count} = true := by {decision}\nend GoFormal.ImportedRoots.{player}.Range_{start}_{count}\n"

/-- Generate an ordinary Lean executable which imports the untrusted raw data,
expands it using the exact game backend, and writes closed unit data. The outer
audit runs it with its selected memory/disk limits. -/
def expansionFile (output units metadata : FilePath) (size : Nat) (threshold : Int)
    (winner : String) (maxUnits : Nat) (native := true) (inputContext := "standalone-fixture")
    (checkpointDirectory : Option FilePath := none) (checkpointUnits := 500) : IO Unit := do
  let player := side winner
  let cutType := if winner == "white" then "Empty" else s!"(SankoRootCertificate.Cut {size} {size})"
  let cut := if winner == "white" then s!"(fun (_ : Empty) (_ : State {size} {size}) => false)"
    else s!"SankoRootCertificate.cutCheck ({threshold})"
  let quotedUnits := (toJson units.toString).compress
  let quotedMetadata := (toJson metadata.toString).compress
  let quotedContext := (toJson inputContext).compress
  let quotedCheckpoint := (toJson (checkpointDirectory.getD
    (FilePath.mk (metadata.toString ++ ".checkpoint"))).toString).compress
  let checkpointSetup := s!"  let checkpointContext := Hash.digest ((Lean.Json.mkObj [(\"input\", Lean.toJson {quotedContext}), (\"size\", Lean.toJson ({size} : Nat)), (\"winner\", Lean.toJson \"{winner}\"), (\"threshold\", Lean.toJson ({threshold} : Int)), (\"raw\", Lean.toJson (← Hash.file \"GoFormal/Audit{player}RawData.lean\"))]).compress.toUTF8)\n  let store ← ExpansionCheckpoint.create {quotedCheckpoint} checkpointContext\n  let restored ← ExpansionCheckpoint.restore store (fun ordinal value => NodeData.decode {size} ordinal rawNodes value) RenderState.memoKey (GameSpec.UnitDagChecker.checkEntry backend .{winner} (Outcome.ThresholdWin .{winner} ({threshold})) ({cut}))\n  let buffer ← IO.mkRef (restored : ExpandUnits.Buffer (State {size} {size}) (Move {size} {size}) {cutType})\n"
  let source := s!"import GoFormal.Audit{player}RawData\nimport GoFormal.StateEquality\nimport Tools.Audit.UnitEmit\nimport Tools.Audit.ExpansionCheckpoint\nopen GoFormal GoFormal.Audit GoFormal.ImportedRoots.{player}\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\ndef main : IO Unit := do\n  let backend := Rules.sanko.playoutBackend rfl {size} {size}\n{checkpointSetup}  let root ← ExpandUnits.expand backend .{winner} (Outcome.ThresholdWin .{winner} ({threshold})) ({cut}) rawNodes RenderState.memoKey {maxUnits} buffer State.initial rawRoot {checkpointUnits} (fun saved => ExpansionCheckpoint.commit store saved NodeData.encode)\n  let some root := root | throw (IO.userError \"Raw strategy does not cover the actual game states\")\n  let saved ← buffer.get\n  ExpansionCheckpoint.commit store saved NodeData.encode\n  UnitEmit.data {quotedUnits} {size} \"{winner}\" saved root {native} {quotedContext}\n  let terminalNodes := saved.entries.foldl (fun total entry => match entry.node with | .terminal => total + 1 | _ => total) 0\n  let cutNodes := saved.entries.foldl (fun total entry => match entry.node with | .cut _ => total + 1 | _ => total) 0\n  let report := Lean.Json.mkObj [(\"nodes\", Lean.toJson saved.entries.size), (\"root\", Lean.toJson root), (\"terminal_nodes\", Lean.toJson terminalNodes), (\"cut_nodes\", Lean.toJson cutNodes)]\n  IO.FS.writeFile {quotedMetadata} report.pretty\n  IO.println (\"AUDIT_GENERATED_UNITS \" ++ report.compress)\n  (← IO.getStdout).flush\n"
  IO.FS.writeFile output source

def finalFile (output : FilePath) (size : Nat) (threshold : Int) (winner : String)
    (ranges : Array (Nat × Nat)) (total : Nat) : IO Unit := do
  let player := side winner
  let args := arguments size threshold winner
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn s!"import GoFormal.Audit{player}Units\nimport GoFormal.GameValue"
    let mut covered := 0
    for (start, count) in ranges do
      unless start == covered && count > 0 do throw (IO.userError "Proof ranges do not cover a contiguous prefix")
      covered := covered + count
      handle.putStrLn s!"import GoFormal.Audit{player}Range_{start}_{count}"
    unless covered == total do throw (IO.userError "Proof range total mismatch")
    handle.putStrLn s!"namespace GoFormal.ImportedRoots\nopen {player} GameSpec.UnitDagChecker\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384"
    if winner == "black" then
      handle.putStrLn s!"def boardSize : Nat := {size}\ndef boardPoints : Int := {(threshold + 1) / 2}"
    let stem := if winner == "white" then "audit_white_root_strategy" else "audit_root_strategy"
    handle.putStrLn s!"theorem {stem} : Nonempty ((Rules.sanko.playoutSpec rfl {size} {size}).Certificate .{winner} (Outcome.ThresholdWin .{winner} ({threshold})) (State.initial : State {size} {size}) (State.initial : State {size} {size}).terminationRank) := by"
    handle.putStrLn s!"  have p0 := CheckedChunks.prefix_zero (checkEntry {args})"
    let mut n := 0
    for (start, count) in ranges do
      handle.putStrLn s!"  have p{n + 1} := CheckedChunks.append_prefix p{n} (show CheckedChunks.checkRange (checkEntry {args}) {start} {count} = true from {player}.Range_{start}_{count}.checked)"
      n := n + 1
    handle.putStrLn s!"  have valid := prefix_valid {args} (by simpa only [unit_count] using p{n})"
    let cutSound := if winner == "white" then "(by intro witness; exact Empty.elim witness)"
      else s!"(SankoRootCertificate.cut_sound ({threshold}))"
    handle.putStrLn s!"  have strategy := all_sound {args} State.terminationRank State.sanko_step_rank_lt {cutSound} valid unitRoot unitRootEntry unit_root_lookup"
    handle.putStrLn "  simpa only [unit_root_state] using strategy"
    if winner == "white" then
      handle.putStrLn s!"theorem audit_white_bound : WhiteCanLimitTo Rules.sanko (State.initial : State {size} {size}) {(threshold - 1) / 2} := WhiteCanLimitTo.of_certificate rfl {stem}"
    handle.putStrLn s!"#print axioms {stem}\nend GoFormal.ImportedRoots"


end GoFormal.Audit.UnitSource
