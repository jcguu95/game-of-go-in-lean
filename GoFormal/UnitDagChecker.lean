import GoFormal.RankedDagChecker
import GoFormal.CheckedChunks

/-! Independent local strategy obligations. Each entry carries its exact state.
Earlier entries supply continuations; every actual successor is matched against
that full state, never against a board hash. Range checks can be compiled and
saved separately, then combined without running a recursive root search again. -/
namespace GoFormal.GameSpec.UnitDagChecker
universe u v w x

structure Entry (State : Type u) (Action : Type v) (Cut : Type x) where
  state : State
  node : RankedDagChecker.Node Action Cut

variable {g : GameSpec.{u, v, w}} [DecidableEq g.State]
    (e : g.Executable) (winner : Color) (goal : g.Result → Prop)
    [DecidablePred goal] {Cut : Type x} (cutCheck : Cut → g.State → Bool)
    (entries : Array (Entry g.State g.Action Cut))

def stateMatches (s : g.State) (i : Nat) : Bool :=
  match entries[i]? with
  | none => false
  | some entry => decide (entry.state = s)

theorem stateMatches_sound (s : g.State) (i : Nat)
    (checked : stateMatches entries s i = true) :
    ∃ entry, entries[i]? = some entry ∧ entry.state = s := by
  cases lookup : entries[i]? with
  | none => simp [stateMatches, lookup] at checked
  | some entry => exact ⟨entry, rfl, by simpa [stateMatches, lookup] using checked⟩

/-- Checks one local obligation, with no recursive evaluation of its children. -/
def checkEntry (i : Nat) : Bool :=
  match entries[i]? with
  | none => false
  | some entry => match entry.node with
    | .terminal => e.leafOK goal entry.state
    | .cut witness => cutCheck witness entry.state
    | .choose action indices =>
        decide (g.controller entry.state = .player winner) &&
        (!(e.successors entry.state action).isEmpty &&
          DagChecker.children (stateMatches entries) i (e.successors entry.state action) indices)
    | .respond indices =>
        decide (g.controller entry.state ≠ .player winner) &&
        (!(e.targets entry.state).isEmpty &&
          DagChecker.children (stateMatches entries) i (e.targets entry.state) indices)
    | .respondAll indices =>
        decide (g.controller entry.state ≠ .player winner) &&
        (!(e.targets entry.state).isEmpty &&
          RankedDagChecker.actionChildren e (stateMatches entries) i entry.state
            (e.actions entry.state) indices)

def AllValid : Prop :=
  ∀ i entry, entries[i]? = some entry → checkEntry e winner goal cutCheck entries i = true

theorem all_sound (rank : g.State → Nat)
    (stepRank : ∀ {s action t}, g.Step s action t → rank t < rank s)
    (cutSound : ∀ witness s, cutCheck witness s = true →
      Nonempty (g.Certificate winner goal s (rank s)))
    (valid : AllValid e winner goal cutCheck entries)
    (i : Nat) (entry : Entry g.State g.Action Cut) (lookup : entries[i]? = some entry) :
    Nonempty (g.Certificate winner goal entry.state (rank entry.state)) := by
  classical
  induction i using Nat.strong_induction_on generalizing entry with
  | ind i ih =>
      have checked := valid i entry lookup
      have continuation : ∀ t j, j < i → stateMatches entries t j = true →
          Nonempty (g.Certificate winner goal t (rank t)) := by
        intro t j lower matched
        obtain ⟨child, childLookup, same⟩ := stateMatches_sound entries t j matched
        subst t
        exact ih j lower child childLookup
      cases nodeEq : entry.node with
      | terminal =>
          have leaf : e.leafOK goal entry.state = true := by
            simpa [checkEntry, lookup, nodeEq] using checked
          obtain ⟨terminal, result, good⟩ := e.leafOK_sound goal entry.state leaf
          exact ⟨.stop terminal result good⟩
      | cut witness =>
          exact cutSound witness entry.state (by simpa [checkEntry, lookup, nodeEq] using checked)
      | choose action indices =>
          obtain ⟨owner, enabled, children⟩ :
              g.controller entry.state = .player winner ∧
              (!(e.successors entry.state action).isEmpty) = true ∧
              DagChecker.children (stateMatches entries) i (e.successors entry.state action) indices = true := by
            simpa only [checkEntry, lookup, nodeEq, Bool.and_eq_true, decide_eq_true_eq] using checked
          obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
          have actual := (e.successors_correct entry.state action target).mp member
          have positive := stepRank actual
          cases budgetEq : rank entry.state with
          | zero => omega
          | succ budget =>
              refine ⟨.choose owner action ⟨target, actual⟩ ?_⟩
              intro t step
              apply Classical.choice
              obtain ⟨j, lower, matched⟩ := DagChecker.children_sound _ i _ indices children
                t ((e.successors_correct entry.state action t).mpr step)
              obtain ⟨child⟩ := continuation t j lower matched
              have decrease := stepRank step
              exact ⟨child.weaken (by omega)⟩
      | respond indices =>
          obtain ⟨owner, enabled, children⟩ :
              g.controller entry.state ≠ .player winner ∧
              (!(e.targets entry.state).isEmpty) = true ∧
              DagChecker.children (stateMatches entries) i (e.targets entry.state) indices = true := by
            simpa only [checkEntry, lookup, nodeEq, Bool.and_eq_true, decide_eq_true_eq] using checked
          obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
          obtain ⟨action, actual⟩ := (e.mem_targets entry.state target).mp member
          have positive := stepRank actual
          cases budgetEq : rank entry.state with
          | zero => omega
          | succ budget =>
              refine ⟨.respond owner ⟨action, target, actual⟩ ?_⟩
              intro action t step
              apply Classical.choice
              obtain ⟨j, lower, matched⟩ := DagChecker.children_sound _ i _ indices children
                t ((e.mem_targets entry.state t).mpr ⟨action, step⟩)
              obtain ⟨child⟩ := continuation t j lower matched
              have decrease := stepRank step
              exact ⟨child.weaken (by omega)⟩
      | respondAll indices =>
          obtain ⟨owner, enabled, children⟩ :
              g.controller entry.state ≠ .player winner ∧
              (!(e.targets entry.state).isEmpty) = true ∧
              RankedDagChecker.actionChildren e (stateMatches entries) i entry.state
                (e.actions entry.state) indices = true := by
            simpa only [checkEntry, lookup, nodeEq, Bool.and_eq_true, decide_eq_true_eq] using checked
          obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
          obtain ⟨action, actual⟩ := (e.mem_targets entry.state target).mp member
          have positive := stepRank actual
          cases budgetEq : rank entry.state with
          | zero => omega
          | succ budget =>
              refine ⟨.respond owner ⟨action, target, actual⟩ ?_⟩
              intro action t step
              apply Classical.choice
              obtain ⟨j, lower, matched⟩ := RankedDagChecker.actionChildren_sound e _ i entry.state
                (e.actions entry.state) indices children action (e.actions_complete step) t step
              obtain ⟨child⟩ := continuation t j lower matched
              have decrease := stepRank step
              exact ⟨child.weaken (by omega)⟩

def checkRange (start count : Nat) : Bool :=
  (List.range count).all fun offset => checkEntry e winner goal cutCheck entries (start + offset)

theorem range_sound (start count offset : Nat)
    (checked : checkRange e winner goal cutCheck entries start count = true)
    (inside : offset < count) : checkEntry e winner goal cutCheck entries (start + offset) = true :=
  List.all_eq_true.mp checked offset (List.mem_range.mpr inside)

/-- The coverage proof and independently checked ranges establish every local
obligation. The final assembly never repeats the recursive game search. -/
theorem ranges_valid (ranges : List (Nat × Nat))
    (covers : ∀ i entry, entries[i]? = some entry →
      ∃ start count, (start, count) ∈ ranges ∧ start ≤ i ∧ i < start + count)
    (checked : ∀ start count, (start, count) ∈ ranges →
      checkRange e winner goal cutCheck entries start count = true) :
    AllValid e winner goal cutCheck entries := by
  intro i entry lookup
  obtain ⟨start, count, member, lower, upper⟩ := covers i entry lookup
  have within : i - start < count := by omega
  have sum : start + (i - start) = i := by omega
  simpa only [sum] using range_sound e winner goal cutCheck entries start count (i - start)
    (checked start count member) within

/-- A compact chain of saved range proofs covers the complete immutable table.
The bound comes from an actual lookup, not a producer's progress count. -/
theorem prefix_valid
    (checked : CheckedChunks.PrefixAccepted
      (checkEntry e winner goal cutCheck entries) entries.size) :
    AllValid e winner goal cutCheck entries := by
  intro i entry lookup
  have bound : i < entries.size := by
    by_contra outside
    have missing : entries[i]? = none := by
      simp [show ¬ i < entries.size from by omega]
    rw [missing] at lookup
    cases lookup
  exact checked i bound

#print axioms all_sound
#print axioms ranges_valid
end GoFormal.GameSpec.UnitDagChecker
