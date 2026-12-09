import Tools.Audit.StateData
import GoFormal.StateEquality

open Lean GoFormal GoFormal.Audit

private def roundTrip (state : State 2 2) : IO Unit := do
  let encoded := StateData.encode state
  let decoded ← StateData.decode 2 2 (← asIO (Json.parse encoded.compress))
  ensure (decide (decoded = state)) "Complete-state transport changed a game field"

private def rejects (value : Json) : IO Unit := do
  let rejected ← try
    let _ ← StateData.decode 2 2 value
    pure false
  catch _ => pure true
  ensure rejected "Malformed state transport was accepted"

def main : IO Unit := do
  roundTrip State.initial
  let board : Board 2 2 := fun point =>
    if point = (0, 0) then some .black else if point = (1, 1) then some .white else none
  let state : State 2 2 := {
    board, toMove := .white,
    history := [{board, toMove := .white, stoneMover := some .black},
      {board := Board.empty, toMove := .black}],
    consecutivePasses := 2, prisoners := {black := 3, white := 7},
    proposal := some {
      marking := {dead := {(0, 0)}, neutral := {(0, 1)}},
      acceptedBlack := true, acceptedWhite := false}}
  for phase in [Phase.playing, .agreement, .finished (.scored (-3)),
      .finished (.resigned .white), .finished .draw, .finished .noResult] do
    roundTrip {state with phase}
  let encoded := StateData.encode state
  let fields ← asIO encoded.getObj?
  let replaceBoard := fun value => Json.mkObj
    (fields.toList.map fun (key, old) => (key, if key == "board" then value else old))
  rejects (replaceBoard (Json.mkObj [("black", toJson (1 : Nat)), ("white", toJson (1 : Nat))]))
  rejects (replaceBoard (Json.mkObj [("black", toJson (16 : Nat)), ("white", toJson (0 : Nat))]))
  rejects (Json.mkObj [])
  IO.println "AUDIT_COMPLETE_STATE_TRANSPORT_TESTS_PASSED"
