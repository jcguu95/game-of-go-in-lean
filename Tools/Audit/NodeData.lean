import Tools.Audit.StateData
import Tools.Audit.ExpandUnits

/-! Structured candidate obligations. Cut witnesses are taken from the pinned
raw dictionary; fetched bytes can never supply Lean source or proof terms. -/
namespace GoFormal.Audit.NodeData
open Lean GameSpec

private def action {size : Nat} : Move size size → Json
  | .pass => Json.mkObj [("kind", toJson "pass")]
  | .resign => Json.mkObj [("kind", toJson "resign")]
  | .place point => Json.mkObj [("kind", toJson "place"),
      ("row", toJson point.1.val), ("col", toJson point.2.val)]

private def node {size : Nat} {Cut : Type} : RankedDagChecker.Node (Move size size) Cut → Json
  | .terminal => Json.mkObj [("kind", toJson "terminal")]
  | .cut _ => Json.mkObj [("kind", toJson "cut")]
  | .choose move children => Json.mkObj [("kind", toJson "choose"),
      ("action", action move), ("children", toJson children)]
  | .respond children => Json.mkObj [("kind", toJson "respond"), ("children", toJson children)]
  | .respondAll children => Json.mkObj [("kind", toJson "respondAll"), ("children", toJson children)]

def encode {size : Nat} {Cut : Type} (ordinal origin : Nat)
    (entry : UnitDagChecker.Entry (State size size) (Move size size) Cut) : Json :=
  Json.mkObj [("version", toJson (1 : Nat)), ("ordinal", toJson ordinal),
    ("origin", toJson origin), ("state", StateData.encode entry.state), ("node", node entry.node)]

private def decodeAction (size : Nat) (value : Json) : IO (Move size size) := do
  match ← asIO (value.getObjValAs? String "kind") with
  | "pass" => return .pass
  | "resign" => return .resign
  | "place" =>
    let row ← asIO (value.getObjValAs? Nat "row")
    let col ← asIO (value.getObjValAs? Nat "col")
    if hr : row < size then
      if hc : col < size then return .place (⟨row, hr⟩, ⟨col, hc⟩)
      else throw (IO.userError "Move column outside the board")
    else throw (IO.userError "Move row outside the board")
  | _ => throw (IO.userError "Unknown move kind")

def decode {Cut : Type} (size ordinal : Nat)
    (raw : Array (RankedDagChecker.Node (Move size size) Cut)) (value : Json) :
    IO (Nat × UnitDagChecker.Entry (State size size) (Move size size) Cut) := do
  ensure ((← asIO (value.getObjValAs? Nat "version")) == 1) "Unsupported node encoding"
  ensure ((← asIO (value.getObjValAs? Nat "ordinal")) == ordinal) "Wrong node ordinal"
  let origin ← asIO (value.getObjValAs? Nat "origin")
  ensure (origin < raw.size) "Origin outside the pinned raw dictionary"
  let state ← StateData.decode size size (← asIO (value.getObjVal? "state"))
  let value ← asIO (value.getObjVal? "node")
  let node ← match ← asIO (value.getObjValAs? String "kind") with
    | "terminal" => pure .terminal
    | "cut" => match raw[origin]? with
      | some (.cut witness) => pure (.cut witness)
      | _ => throw (IO.userError "Cut origin has no pinned witness")
    | "choose" => pure (.choose (← decodeAction size (← asIO (value.getObjVal? "action")))
        (← asIO (value.getObjValAs? (List Nat) "children")))
    | "respond" => pure (.respond (← asIO (value.getObjValAs? (List Nat) "children")))
    | "respondAll" => pure (.respondAll (← asIO (value.getObjValAs? (List (List Nat)) "children")))
    | _ => throw (IO.userError "Unknown node kind")
  return (origin, {state, node})

end GoFormal.Audit.NodeData
