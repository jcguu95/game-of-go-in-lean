import GoFormal.UnitDagChecker
import Std.Data.HashMap

/-! Untrusted conversion from a raw strategy DAG to exact-state obligations.
The independent UnitDagChecker checks the resulting data. No equivalence of this
producer with the Rust search is required. Cache hits compare full states, so a
bad key cannot identify two different game histories. -/
namespace GoFormal.Audit.ExpandUnits
open GoFormal.GameSpec
structure Buffer (State : Type) (Action : Type) (Cut : Type) where
  entries : Array (UnitDagChecker.Entry State Action Cut) := #[]
  origins : Array Nat := #[]
  cache : Std.HashMap String Nat := {}
  lastRejected : Option (Nat × State) := none

variable {g : GameSpec.{0, 0, 0}} [DecidableEq g.State]
    (e : g.Executable) (winner : Color) (goal : g.Result → Prop)
    [DecidablePred goal] {Cut : Type} (cutCheck : Cut → g.State → Bool)

/-- Failed candidate continuations add no invalid entry. Successfully checked
descendants can remain in the buffer and be reused by later candidates.
Raw references must strictly decrease; output references use committed indices.
`stateKey` is a cache hint, never a premise in the accepted proof. -/
partial def expand (raw : Array (RankedDagChecker.Node g.Action Cut))
    (stateKey : g.State → String) (maxEntries : Nat)
    (buffer : IO.Ref (Buffer g.State g.Action Cut)) (s : g.State) (i : Nat)
    (checkpointEvery := 500)
    (checkpoint : Buffer g.State g.Action Cut → IO Unit := fun _ => pure ()) :
    IO (Option Nat) := do
  let key := toString i ++ ":" ++ stateKey s
  let saved ← buffer.get
  if let some j := saved.cache[key]? then
    if let some entry := saved.entries[j]? then
      if entry.state = s then return some j
  let some node := raw[i]? | return none
  let children := fun (targets : List g.State) (indices : List Nat) => do
    let mut found := []
    for target in targets do
      let mut matchIndex := none
      for child in indices do
        if child < i then
          if let some j ← expand raw stateKey maxEntries buffer target child checkpointEvery checkpoint then
            matchIndex := some j
            break
      let some j := matchIndex | return none
      found := found ++ [j]
    return some found
  let candidate ← match node with
    | .terminal => pure (some (.terminal : RankedDagChecker.Node g.Action Cut))
    | .cut witness => pure (some (.cut witness))
    | .choose action indices => do
      if let some matched ← children (e.successors s action) indices then
        pure (some (.choose action matched))
      else pure none
    | .respond indices => do
      if let some matched ← children (e.targets s) indices then
        pure (some (.respond matched))
      else pure none
    | .respondAll indices => do
      let actions := e.actions s
      if actions.length != indices.length then pure none
      else
        let mut slots := []
        for (action, references) in actions.zip indices do
          let some matched ← children (e.successors s action) references | return none
          slots := slots ++ [matched]
        pure (some (.respondAll slots))
  let some node := candidate | return none
  let saved ← buffer.get
  if saved.entries.size ≥ maxEntries then
    throw (IO.userError "Exact-state expansion exceeds the configured unit bound")
  let j := saved.entries.size
  let entries := saved.entries.push {state := s, node}
  unless UnitDagChecker.checkEntry e winner goal cutCheck entries j do
    buffer.modify fun value => {value with lastRejected := some (i, s)}
    return none
  buffer.set {entries, origins := saved.origins.push i, cache := saved.cache.insert key j, lastRejected := saved.lastRejected}
  if checkpointEvery > 0 && (j + 1) % checkpointEvery == 0 then
    checkpoint (← buffer.get)
  if (j + 1) % 1024 == 0 then
    IO.println s!"AUDIT_EXPANDED_UNITS {j + 1} (total unknown during expansion)"
    (← IO.getStdout).flush
  return some j

end GoFormal.Audit.ExpandUnits
