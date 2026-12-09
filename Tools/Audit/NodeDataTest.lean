import Tools.Audit.NodeData
import GoFormal.StateEquality

open Lean GoFormal GoFormal.Audit GoFormal.GameSpec

private def rejects (raw : Array (RankedDagChecker.Node (Move 2 2) Nat))
    (ordinal : Nat) (value : Json) : IO Unit := do
  let rejected ← try
    let _ ← NodeData.decode 2 ordinal raw value
    pure false
  catch _ => pure true
  ensure rejected "Malformed node transport was accepted"

def main : IO Unit := do
  let raw : Array (RankedDagChecker.Node (Move 2 2) Nat) := #[.terminal, .cut 37]
  let state : State 2 2 := State.initial
  let candidates : List (RankedDagChecker.Node (Move 2 2) Nat) :=
    [.terminal, .cut 37, .choose .pass [0], .choose .resign [],
      .choose (.place (1, 0)) [0, 1], .respond [0, 1], .respondAll [[0], [], [1]]]
  for candidate in candidates do
    let entry : UnitDagChecker.Entry (State 2 2) (Move 2 2) Nat := {state, node := candidate}
    let encoded := NodeData.encode 4 1 entry
    let (origin, restored) ← NodeData.decode 2 4 raw (← asIO (Json.parse encoded.compress))
    ensure (origin == 1 && NodeData.encode 4 origin restored == encoded)
      "Node transport changed the state, action, witness or child references"
  let cutEntry : UnitDagChecker.Entry (State 2 2) (Move 2 2) Nat := {state, node := .cut 37}
  rejects raw 4 (NodeData.encode 4 0 cutEntry)
  rejects raw 5 (NodeData.encode 4 1 cutEntry)
  rejects raw 4 (NodeData.encode 4 2 cutEntry)
  IO.println "AUDIT_STRUCTURED_NODE_TRANSPORT_TESTS_PASSED"
