import Tools.Audit.Emit
import Tools.Audit.ExpandUnits
import Tools.Audit.RenderState
import Tools.Audit.UnitSource
import Tools.Audit.Manifest
import Tools.Audit.NodeData

namespace GoFormal.Audit.UnitEmit
open Lean System GameSpec

private def indices (values : List Nat) : String :=
  "[" ++ String.intercalate ", " (values.map toString) ++ "]"

private def move {size : Nat} : Move size size → String
  | .pass => ".pass"
  | .resign => ".resign"
  | .place p => s!"(.place ({p.1.val}, {p.2.val}))"

private def node {size : Nat} {Cut : Type} (origin : Nat) :
    RankedDagChecker.Node (Move size size) Cut → String
  | .terminal => ".terminal"
  | .cut _ => s!"(match (rawNodes[{origin}]? : Option (SankoRootCertificate.Node {size} {size})) with | some (GameSpec.RankedDagChecker.Node.cut witness) => GameSpec.RankedDagChecker.Node.cut witness | _ => GameSpec.RankedDagChecker.Node.terminal)"
  | .choose action children => s!".choose {move action} {indices children}"
  | .respond children => s!".respond {indices children}"
  | .respondAll children => ".respondAll [" ++ String.intercalate ", " (children.map indices) ++ "]"

private def side (winner : String) : String := if winner == "white" then "White" else "Black"

def data {Cut : Type} (output : FilePath) (size : Nat) (winner : String)
    (buffer : ExpandUnits.Buffer (State size size) (Move size size) Cut) (root : Nat) (native := true) (inputContext := "standalone-fixture") : IO Unit := do
  unless root < buffer.entries.size && buffer.origins.size == buffer.entries.size do
    throw (IO.userError "Invalid expanded root or origin inventory")
  let player := side winner
  let decision := if native then "native_decide" else "decide +kernel"
  let cutType := if winner == "white" then "Empty" else s!"(SankoRootCertificate.Cut {size} {size})"
  let render := fun i => do
    let some entry := buffer.entries[i]? | throw (IO.userError "Missing expanded unit")
    let some origin := buffer.origins[i]? | throw (IO.userError "Missing expanded origin")
    pure ("⟨" ++ RenderState.state entry.state ++ ", " ++ node origin entry.node ++ "⟩")
  -- The pack inventory is untrusted transport data, not a proof checkpoint.
  -- Bind its semantic inputs, including the imported raw cut dictionary. Host
  -- names and resource settings must not identify the obligation.
  let context ← if inputContext.length == 64 then pure inputContext else do
    let raw := output.parent.get! / s!"Audit{player}RawData.lean"
    pure (Hash.digest (Json.mkObj [
      ("input_context", toJson inputContext), ("version", toJson (1 : Nat)),
      ("size", toJson size), ("winner", toJson winner),
      ("raw_source_sha256", toJson (← Hash.file raw)),
      ("unit_emitter_sha256", toJson (← Hash.file (FilePath.mk "Tools/Audit/UnitEmit.lean"))),
      ("unit_checker_sha256", toJson (← Hash.file (FilePath.mk "GoFormal/UnitDagChecker.lean")))]).compress.toUTF8)
  let packDirectory := output.parent.get! / s!"Audit{player}UnitPacks"
  let manifest ← Units.saveRecords packDirectory context buffer.entries.size fun i => do
    let some entry := buffer.entries[i]? | throw (IO.userError "Missing packed unit")
    let some origin := buffer.origins[i]? | throw (IO.userError "Missing packed origin")
    let payload := (NodeData.encode i origin entry).compress.toUTF8
    pure ({kind := "node", payload} : Units.Record)
  IO.println s!"AUDIT_UNIT_MANIFEST {manifest.identity} {manifest.count} nodes; {manifest.packs.size} packs"
  (← IO.getStdout).flush
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn s!"import GoFormal.Audit{player}RawData\nimport GoFormal.UnitDagChecker\nimport GoFormal.StateEquality\nimport Lean.Elab.Tactic.Decide\nnamespace GoFormal.ImportedRoots.{player}\nopen GameSpec.UnitDagChecker\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\nset_option Elab.async false"
    Emit.array handle "unitEntries" s!"(Entry (State {size} {size}) (Move {size} {size}) {cutType})"
      buffer.entries.size render false
    handle.putStrLn s!"def unitRoot : Nat := {root}"
    handle.putStrLn s!"def unitRootEntry : Entry (State {size} {size}) (Move {size} {size}) {cutType} := {← render root}"
    handle.putStrLn s!"theorem unit_count : unitEntries.size = {buffer.entries.size} := by rfl"
    handle.putStrLn "theorem unit_root_lookup : unitEntries[unitRoot]? = some unitRootEntry := by rfl"
    handle.putStrLn s!"theorem unit_root_state : unitRootEntry.state = (State.initial : State {size} {size}) := by {decision}\nend GoFormal.ImportedRoots.{player}"

abbrev rangeFile := UnitSource.rangeFile
abbrev expansionFile := UnitSource.expansionFile
abbrev finalFile := UnitSource.finalFile

end GoFormal.Audit.UnitEmit
