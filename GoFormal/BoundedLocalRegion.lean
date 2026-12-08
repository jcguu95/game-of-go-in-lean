import GoFormal.LocalRegion

/-! An equivalent local backend with fewer flood rounds. This optimization
changes executable work, not the local game or its certificate proposition. -/
namespace GoFormal
namespace Board
variable {rows cols : Nat}

theorem component_eq_flood_of_fixed (b : Board rows cols) (p : Point rows cols) (n : Nat)
    (fixed : b.expand (b.flood p n) = b.flood p n) : b.component p = b.flood p n := by
  apply Finset.Subset.antisymm
  · intro q member
    have reached := (b.mem_component_iff p q).mp member
    rw [SimpleGraph.reachable_iff_reflTransGen] at reached
    clear member
    induction reached with
    | refl => exact b.root_mem_flood p n
    | tail _ edge ih =>
        have expanded : _ ∈ b.expand (b.flood p n) :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ih, edge⟩)
        simpa only [fixed] using expanded
  · intro q member
    exact (b.mem_component_iff p q).mpr (b.flood_sound p n q member)

end Board

namespace LocalRegion
variable {rows cols : Nat}

private theorem occupied_flood_subset (stones : Finset (Point rows cols))
    (p : Point rows cols) (member : p ∈ stones) (n : Nat) :
    Board.flood (fun q => if q ∈ stones then some Color.black else none) p n ⊆ stones := by
  let board : Board rows cols := fun q => if q ∈ stones then some .black else none
  intro q reached
  have inComponent : q ∈ board.component p :=
    (board.mem_component_iff p q).mpr (board.flood_sound p n q reached)
  have same := board.component_color inComponent
  by_contra outside
  simp [board, member, outside] at same

/-- An occupied chain has at most `stones.card` vertices. Unoccupied roots
retain the original full-board semantics, including connected empty points. -/
def boundedChain (stones : Finset (Point rows cols)) (p : Point rows cols) :
    Finset (Point rows cols) :=
  if p ∈ stones then
    Board.flood (fun q => if q ∈ stones then some Color.black else none) p stones.card
  else chain stones p

theorem boundedChain_eq (stones : Finset (Point rows cols)) (p : Point rows cols) :
    boundedChain stones p = chain stones p := by
  by_cases occupied : p ∈ stones
  · let board : Board rows cols := fun q => if q ∈ stones then some .black else none
    have bounded : (board.flood p stones.card).card ≤ stones.card :=
      Finset.card_le_card (occupied_flood_subset stones p occupied stones.card)
    have fixed : board.expand (board.flood p stones.card) = board.flood p stones.card := by
      rcases board.flood_card_or_fixed p stones.card with tooLarge | fixed
      · omega
      · exact fixed
    simpa only [boundedChain, ite_eq_left occupied, chain] using
      (board.component_eq_flood_of_fixed p stones.card fixed).symm
  · simp only [boundedChain, ite_eq_right occupied]

def Config.boundedConnected (c : Config rows cols) (s : Position rows cols) : Finset (Point rows cols) :=
  (s.fills ∩ c.anchors).biUnion (boundedChain s.fills)

theorem Config.boundedConnected_eq (c : Config rows cols) (s : Position rows cols) :
    c.boundedConnected s = c.connected s := by
  exact congrArg (Finset.biUnion (s.fills ∩ c.anchors)) (funext (boundedChain_eq s.fills))

def Config.boundedReady (c : Config rows cols) (s : Position rows cols) : Prop :=
  s.white = ∅ ∧ s.fills ⊆ c.boundedConnected s ∧
    c.empty s ⊆ c.anchors ∪ adjacentTo (c.boundedConnected s)

instance (c : Config rows cols) : DecidablePred c.boundedReady := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Config.boundedReady_iff (c : Config rows cols) (s : Position rows cols) :
    c.boundedReady s ↔ c.ready s := by
  simp only [boundedReady, ready, boundedConnected_eq]

def Config.boundedStopped (c : Config rows cols) (s : Position rows cols) : Bool :=
  s.failed || decide (c.boundedReady s)

theorem Config.boundedStopped_eq (c : Config rows cols) (s : Position rows cols) :
    c.boundedStopped s = c.stopped s := by
  have same : c.boundedReady s = c.ready s := propext (c.boundedReady_iff s)
  simp only [boundedStopped, stopped, same]

def boundedCaptured (p : Point rows cols) (stones spaces : Finset (Point rows cols)) :
    Finset (Point rows cols) :=
  (Board.neighbors p ∩ stones).biUnion fun q =>
    if liberties (boundedChain stones q) spaces = ∅ then boundedChain stones q else ∅

theorem boundedCaptured_eq (p : Point rows cols) (stones spaces : Finset (Point rows cols)) :
    boundedCaptured p stones spaces = captured p stones spaces := by
  simp only [boundedCaptured, captured, boundedChain_eq]

def Config.boundedPlay? (c : Config rows cols) (s : Position rows cols) (m : Action rows cols) :
    Option (Position rows cols) :=
  if c.boundedStopped s then none else
  if ¬ c.valid s then none else
  match s.toMove, m with
  | .white, .pass => some { s with toMove := .black }
  | .black, .pass => none
  | .white, .place p =>
    if p ∉ c.empty s then none else
    let white := insert p s.white
    let spaces := c.region \ (white ∪ s.fills)
    let interior := s.fills \ c.boundedConnected s
    if boundedCaptured p interior spaces ≠ ∅ then
      some { s with white := white, toMove := .black, failed := true }
    else if liberties (boundedChain white p) spaces = ∅ then none else
      some { s with white := white, toMove := .black }
  | .black, .place p =>
    if p ∉ c.empty s then none else
    if !c.allowInterior && decide (p ∉ c.anchors ∪ adjacentTo s.fills) then none else
    let fills := insert p s.fills
    let spaces := c.region \ (s.white ∪ fills)
    let white := s.white \ boundedCaptured p s.white spaces
    let spaces := c.region \ (white ∪ fills)
    if Disjoint (boundedChain fills p) c.anchors ∧ liberties (boundedChain fills p) spaces = ∅
      then none else some { s with white := white, fills := fills, toMove := .white }

theorem Config.boundedPlay?_eq (c : Config rows cols) (s : Position rows cols) (m : Action rows cols) :
    c.boundedPlay? s m = c.play? s m := by
  simp only [boundedPlay?, play?, boundedStopped_eq, boundedConnected_eq,
    boundedCaptured_eq, boundedChain_eq]
  rfl

/-- The original game specification and result are retained. Executable
successors and terminal tests use the proved equivalent bounded operations. -/
def Config.boundedBackend (c : Config rows cols) : c.spec.Executable where
  actions _ := actions rows cols
  successors s m := (c.boundedPlay? s m).toList
  actions_complete := fun _ => mem_actions _
  successors_correct := by
    intro s m t
    change t ∈ (c.boundedPlay? s m).toList ↔ c.play? s m = some t
    rw [boundedPlay?_eq]
    cases h : c.play? s m <;> simp [Option.toList, eq_comm]
  terminal := c.boundedStopped
  terminal_correct := fun s => by simp only [boundedStopped_eq]
  results s := if c.boundedStopped s then [!s.failed] else []
  results_correct := by
    intro s o
    change o ∈ (if c.boundedStopped s then [!s.failed] else []) ↔
      c.stopped s = true ∧ o = !s.failed
    rw [boundedStopped_eq]
    cases c.stopped s <;> simp

#print axioms boundedChain_eq
#print axioms Config.boundedPlay?_eq
end LocalRegion
end GoFormal
