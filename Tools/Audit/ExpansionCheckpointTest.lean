import Tools.Audit.ExpansionCheckpoint
import GoFormal.UnitDagCheckerSmoke

open Lean System GoFormal GoFormal.Audit GoFormal.GameSpec
open GoFormal.GameSpec.UnitDagCheckerSmoke

private def encode (ordinal origin : Nat) (entry : UnitDagChecker.Entry Bool Unit Empty) : Json :=
  let node := match entry.node with
    | .terminal => Json.mkObj [("kind", toJson "terminal")]
    | .choose _ children => Json.mkObj [("kind", toJson "choose"), ("children", toJson children)]
    | _ => Json.mkObj [("kind", toJson "unsupported")]
  Json.mkObj [("ordinal", toJson ordinal), ("origin", toJson origin),
    ("state", toJson entry.state), ("node", node)]

private def decode (ordinal : Nat) (value : Json) : IO (Nat × UnitDagChecker.Entry Bool Unit Empty) := do
  ensure ((← asIO (value.getObjValAs? Nat "ordinal")) == ordinal) "Wrong test ordinal"
  let origin ← asIO (value.getObjValAs? Nat "origin")
  let state ← asIO (value.getObjValAs? Bool "state")
  let value ← asIO (value.getObjVal? "node")
  let node ← match ← asIO (value.getObjValAs? String "kind") with
    | "terminal" => pure .terminal
    | "choose" => pure (.choose () (← asIO (value.getObjValAs? (List Nat) "children")))
    | _ => throw (IO.userError "Unsupported test node")
  return (origin, {state, node})

def main : IO Unit := do
  let directory := (← IO.currentDir) / s!"expansion-checkpoint-test-{← IO.monoNanosNow}"
  let context := Hash.digest "complete-semantic-inputs-v1".toUTF8
  let store ← ExpansionCheckpoint.create directory context
  let store := {store with maxRecords := 1}
  let cut (_ : Empty) (_ : Bool) := false
  let check := UnitDagChecker.checkEntry backend .black goal cut
  let buffer : ExpandUnits.Buffer Bool Unit Empty := {
    entries := #[{state := false, node := .terminal}, {state := true, node := .choose () [0]}],
    origins := #[0, 1]}
  ExpansionCheckpoint.commit store {buffer with
    entries := buffer.entries.extract 0 1,
    origins := #[0]} encode
  ExpansionCheckpoint.commit store buffer encode
  ExpansionCheckpoint.commit store buffer encode
  ensure ((← store.manifest.get).packs.size == 2) "Checkpoint rewrote completed records"
  let resumed ← ExpansionCheckpoint.create directory context
  let restored ← ExpansionCheckpoint.restore resumed decode toString check
  ensure (restored.entries.size == 2 && restored.origins == #[0, 1] &&
    UnitDagChecker.checkRange backend .black goal cut restored.entries 0 2)
    "Checkpoint did not restore a checked prefix"
  let wrong ← ExpansionCheckpoint.create directory (Hash.digest "other-inputs".toUTF8)
  ensure ((← ExpansionCheckpoint.restore wrong decode toString check).entries.isEmpty)
    "Checkpoint accepted another context"
  let bad ← ExpansionCheckpoint.create (directory / "bad-semantic-data") context
  ExpansionCheckpoint.commit bad {entries := #[{state := true, node := .terminal}], origins := #[0]} encode
  let badReader ← ExpansionCheckpoint.create (directory / "bad-semantic-data") context
  ensure ((← ExpansionCheckpoint.restore badReader decode toString check).entries.isEmpty)
    "Hash-valid but mathematically invalid checkpoint was reused"
  let manifest ← store.manifest.get
  let path := directory / (manifest.packs[1]!.id ++ ".bin")
  IO.FS.writeBinFile path "damaged".toUTF8
  let damaged ← ExpansionCheckpoint.create directory context
  ensure ((← ExpansionCheckpoint.restore damaged decode toString check).entries.isEmpty)
    "Damaged checkpoint was reused"
  IO.println "AUDIT_EXPANSION_CHECKPOINT_TESTS_PASSED"
