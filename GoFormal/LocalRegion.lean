import GoFormal.PlayoutBackend

/-! The conservative local game used by Sanko's closed-region solver.
Its successful result means ready for a later pure-eye continuation, not a
terminal Go score. Virtual permanent walls are represented by anchors. No
equivalence to global Go, region composition or static soundness is asserted. -/
namespace GoFormal.LocalRegion

variable {rows cols : Nat}

structure Config (rows cols : Nat) where
  region : Finset (Point rows cols)
  anchors : Finset (Point rows cols)
  allowInterior : Bool

structure Position (rows cols : Nat) where
  white : Finset (Point rows cols)
  fills : Finset (Point rows cols)
  toMove : Color
  failed : Bool := false
  deriving DecidableEq

inductive Action (rows cols : Nat) where
  | pass
  | place (p : Point rows cols)
  deriving DecidableEq

def adjacentTo (stones : Finset (Point rows cols)) : Finset (Point rows cols) :=
  stones.biUnion Board.neighbors

def chain (stones : Finset (Point rows cols)) (p : Point rows cols) :
    Finset (Point rows cols) :=
  Board.component (fun q => if q ∈ stones then some Color.black else none) p

def Config.connected (c : Config rows cols) (s : Position rows cols) : Finset (Point rows cols) :=
  (s.fills ∩ c.anchors).biUnion (chain s.fills)

def Config.empty (c : Config rows cols) (s : Position rows cols) : Finset (Point rows cols) :=
  c.region \ (s.white ∪ s.fills)

def Config.valid (c : Config rows cols) (s : Position rows cols) : Prop :=
  s.white ⊆ c.region ∧ s.fills ⊆ c.region ∧ Disjoint s.white s.fills

instance (c : Config rows cols) : DecidablePred c.valid := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Config.ready (c : Config rows cols) (s : Position rows cols) : Prop :=
  s.white = ∅ ∧ s.fills ⊆ c.connected s ∧
    c.empty s ⊆ c.anchors ∪ adjacentTo (c.connected s)

instance (c : Config rows cols) : DecidablePred c.ready := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Config.stopped (c : Config rows cols) (s : Position rows cols) : Bool :=
  s.failed || decide (c.ready s)

/-- Liberties are restricted to the region. Anchored Black chains instead
have permanent liberties in their virtual walls and cannot be captured. -/
def liberties (stones spaces : Finset (Point rows cols)) : Finset (Point rows cols) :=
  spaces ∩ adjacentTo stones

def captured (p : Point rows cols) (stones spaces : Finset (Point rows cols)) :
    Finset (Point rows cols) :=
  (Board.neighbors p ∩ stones).biUnion fun q =>
    if liberties (chain stones q) spaces = ∅ then chain stones q else ∅

/-- White can pass. A capture of an interior Black chain is an immediate
local failure, even before White's suicide test, matching the conservative
interior variant. Black cannot pass and its fills are never removed. -/
def Config.play? (c : Config rows cols) (s : Position rows cols) (m : Action rows cols) :
    Option (Position rows cols) :=
  if c.stopped s then none else
  if ¬ c.valid s then none else
  match s.toMove, m with
  | .white, .pass => some { s with toMove := .black }
  | .black, .pass => none
  | .white, .place p =>
    if p ∉ c.empty s then none else
    let white := insert p s.white
    let spaces := c.region \ (white ∪ s.fills)
    let interior := s.fills \ c.connected s
    if captured p interior spaces ≠ ∅ then
      some { s with white := white, toMove := .black, failed := true }
    else if liberties (chain white p) spaces = ∅ then none else
      some { s with white := white, toMove := .black }
  | .black, .place p =>
    if p ∉ c.empty s then none else
    if !c.allowInterior && decide (p ∉ c.anchors ∪ adjacentTo s.fills) then none else
    let fills := insert p s.fills
    let spaces := c.region \ (s.white ∪ fills)
    let white := s.white \ captured p s.white spaces
    let spaces := c.region \ (white ∪ fills)
    if Disjoint (chain fills p) c.anchors ∧ liberties (chain fills p) spaces = ∅
      then none else some { s with white := white, fills := fills, toMove := .white }

abbrev Config.spec (c : Config rows cols) : GameSpec where
  State := Position rows cols
  Action := Action rows cols
  Result := Bool
  controller s := .player s.toMove
  Step s m t := c.play? s m = some t
  Terminal s := c.stopped s = true
  ResultAt s o := c.stopped s = true ∧ o = !s.failed
  terminal_no_step := by
    intro s m t terminal step
    simp [Config.play?, terminal] at step
  result_terminal := fun h => h.1

def actions (rows cols : Nat) : List (Action rows cols) :=
  .pass :: (Playout.points rows cols).map Action.place

@[simp] theorem mem_actions (m : Action rows cols) : m ∈ actions rows cols := by
  cases m <;> simp [actions]

def Config.backend (c : Config rows cols) : c.spec.Executable where
  actions _ := actions rows cols
  successors s m := (c.play? s m).toList
  actions_complete := fun _ => mem_actions _
  successors_correct := by
    intro s m t
    change t ∈ (c.play? s m).toList ↔ c.play? s m = some t
    cases h : c.play? s m <;> simp [Option.toList, eq_comm]
  terminal := c.stopped
  terminal_correct := fun _ => Iff.rfl
  results s := if c.stopped s then [!s.failed] else []
  results_correct := by
    intro s o
    change o ∈ (if c.stopped s then [!s.failed] else []) ↔
      c.stopped s = true ∧ o = !s.failed
    cases c.stopped s <;> simp

/-- A successful local result really satisfies the explicit ready predicate.
This theorem does not assign a global score to that predicate. -/
theorem successful_ready (c : Config rows cols) (s : Position rows cols)
    (h : c.spec.ResultAt s true) : c.ready s ∧ s.failed = false := by
  change c.stopped s = true ∧ true = !s.failed at h
  have hf : s.failed = false := by cases hs : s.failed <;> simp_all
  exact ⟨by simpa [Config.stopped, hf] using h.1, hf⟩

/-- Local transitions never remove a Black fill. A capture is reported as a
failed terminal instead; this is not a statement about global Go captures. -/
theorem Config.fills_monotone (c : Config rows cols) {s t : Position rows cols}
    {m : Action rows cols} (step : c.play? s m = some t) : s.fills ⊆ t.fills := by
  by_cases hs : c.stopped s = true
  · simp [Config.play?, hs] at step
  by_cases hv : c.valid s
  · simp only [Config.play?, hs, hv, not_true_eq_false, ite_false] at step
    cases hm : s.toMove <;> cases m <;> simp only [hm] at step
    all_goals split_ifs at step <;> simp_all
    all_goals subst t
    all_goals first | exact Finset.Subset.refl _ | exact Finset.subset_insert _ _
  · simp [Config.play?, hv] at step

#print axioms Config.fills_monotone

end GoFormal.LocalRegion
