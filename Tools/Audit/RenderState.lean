import GoFormal.GoSemantics

/-! Closed Lean data terms for complete Go states. This is an untrusted data
encoder: independently compiled transition checks and the initial-state equality
validate the emitted states, including every history and protocol field. -/
namespace GoFormal.Audit.RenderState
variable {rows cols : Nat}

private def color : Color → String
  | .black => ".black"
  | .white => ".white"

private def points (set : Finset (Point rows cols)) : String := Id.run do
  let mut members := []
  for p in Playout.points rows cols do
    if p ∈ set then members := members ++ [s!"({p.1.val}, {p.2.val})"]
  return if members.isEmpty then "∅" else "{" ++ String.intercalate ", " members ++ "}"

private def board (value : Board rows cols) : String :=
  s!"(fun p => if p ∈ ({points (value.stones .black)} : Finset (Point {rows} {cols})) then some .black else if p ∈ ({points (value.stones .white)} : Finset (Point {rows} {cols})) then some .white else none)"

private def snapshot (value : Snapshot rows cols) : String :=
  let mover := match value.stoneMover with
    | none => "none"
    | some c => s!"some {color c}"
  "{ board := " ++ board value.board ++ s!", toMove := {color value.toMove}, stoneMover := {mover}" ++ " }"

private def phase : Phase → String
  | .playing => ".playing"
  | .agreement => ".agreement"
  | .finished (.scored margin) => s!".finished (.scored ({margin}))"
  | .finished (.resigned loser) => s!".finished (.resigned {color loser})"
  | .finished .draw => ".finished .draw"
  | .finished .noResult => ".finished .noResult"

private def boardKey (value : Board rows cols) : UInt64 :=
  (Playout.points rows cols).foldl (fun key point =>
    key * 3 + match value point with
      | none => 0
      | some .black => 1
      | some .white => 2) 0

private def colorKey : Color → UInt64
  | .black => 1
  | .white => 2

private def mixKey (key value : UInt64) : UInt64 :=
  (key ^^^ value) * 1099511628211

/-- A compact cache hint, not a serialization or a state identity. Collisions,
including omitted negotiation fields, are harmless to correctness because
ExpandUnits compares the complete state on every cache hit and the independent
checker validates the generated obligations. -/
def memoKey (value : State rows cols) : String := Id.run do
  let mut key := mixKey 14695981039346656037 (boardKey value.board)
  key := mixKey key (colorKey value.toMove)
  key := mixKey key (UInt64.ofNat value.consecutivePasses)
  key := mixKey key (UInt64.ofNat value.prisoners.black)
  key := mixKey key (UInt64.ofNat value.prisoners.white)
  for snapshot in value.history do
    key := mixKey key (boardKey snapshot.board)
    key := mixKey key (colorKey snapshot.toMove)
    key := mixKey key (snapshot.stoneMover.map colorKey |>.getD 0)
  return toString key

def state (value : State rows cols) : String :=
  let history := String.intercalate ", " (value.history.map snapshot)
  let proposal := match value.proposal with
    | none => "none"
    | some p => "some { marking := { dead := " ++ points p.marking.dead ++
        ", neutral := " ++ points p.marking.neutral ++ " }, " ++
        s!"acceptedBlack := {p.acceptedBlack}, acceptedWhite := {p.acceptedWhite}" ++ " }"
  "({ board := " ++ board value.board ++
    s!", toMove := {color value.toMove}, history := [{history}], consecutivePasses := {value.consecutivePasses}, " ++
    "prisoners := { " ++ s!"black := {value.prisoners.black}, white := {value.prisoners.white}" ++
    " }, " ++ s!"phase := {phase value.phase}, proposal := {proposal}" ++
    " } : State " ++ toString rows ++ " " ++ toString cols ++ ")"

end GoFormal.Audit.RenderState
