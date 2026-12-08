import GoFormal.DagChecker
import GoFormal.CertificateBudget

/-! Raw strategy DAGs with independently checked continuation leaves.
The check replays each reference at its actual state. A decreasing game rank
supplies the full continuation budget, including the static leaf strategy. -/
namespace GoFormal.GameSpec.RankedDagChecker
universe u v w x

inductive Node (Action : Type v) (Cut : Type x) where
  | terminal
  | cut (witness : Cut)
  | choose (action : Action) (children : List Nat)
  | respond (children : List Nat)
  | respondAll (children : List (List Nat))
  deriving Inhabited

variable {g : GameSpec.{u, v, w}} (e : g.Executable) (winner : Color)
    (goal : g.Result → Prop) [DecidablePred goal] {Cut : Type x}
    (cutCheck : Cut → g.State → Bool) (nodes : Array (Node g.Action Cut))

/-- One slot per generated action. Illegal actions have no dependencies;
every legal action must cover all of its actual successors. -/
def actionChildren (test : g.State → Nat → Bool) (parent : Nat) (s : g.State) :
    List g.Action → List (List Nat) → Bool
  | [], [] => true
  | action :: actions, indices :: rest =>
      ((e.successors s action).isEmpty ||
        DagChecker.children test parent (e.successors s action) indices) &&
      actionChildren test parent s actions rest
  | _, _ => false

theorem actionChildren_sound (test : g.State → Nat → Bool) (parent : Nat) (s : g.State)
    (actions : List g.Action) (indices : List (List Nat))
    (checked : actionChildren e test parent s actions indices = true) :
    ∀ action ∈ actions, ∀ t, g.Step s action t → ∃ j, j < parent ∧ test t j = true := by
  induction actions generalizing indices with
  | nil => simp
  | cons action actions ih =>
      cases indices with
      | nil => simp [actionChildren] at checked
      | cons head rest =>
          obtain ⟨first, tail⟩ := by
            simpa only [actionChildren, Bool.and_eq_true] using checked
          intro move member t step
          rcases List.mem_cons.mp member with equal | member
          · subst move
            have actual := (e.successors_correct s action t).mpr step
            have nonempty : (e.successors s action).isEmpty = false := by
              cases successorsEq : e.successors s action <;> simp_all
            have childChecks : DagChecker.children test parent (e.successors s action) head = true := by
              simpa [nonempty] using first
            exact DagChecker.children_sound test parent _ head childChecks t actual
          · exact ih rest tail move member t step

def check : Nat → g.State → Nat → Bool
  | 0, s, i => match nodes[i]? with
      | some .terminal => e.leafOK goal s
      | some (.cut witness) => cutCheck witness s
      | _ => false
  | n + 1, s, i => match nodes[i]? with
      | none => false
      | some .terminal => e.leafOK goal s
      | some (.cut witness) => cutCheck witness s
      | some (.choose action indices) =>
          decide (g.controller s = .player winner) &&
          (!(e.successors s action).isEmpty &&
            DagChecker.children (fun t j => check n t j) i (e.successors s action) indices)
      | some (.respond indices) =>
          decide (g.controller s ≠ .player winner) &&
          (!(e.targets s).isEmpty &&
            DagChecker.children (fun t j => check n t j) i (e.targets s) indices)
      | some (.respondAll indices) =>
          decide (g.controller s ≠ .player winner) &&
          (!(e.targets s).isEmpty &&
            actionChildren e (fun t j => check n t j) i s (e.actions s) indices)

theorem check_sound (rank : g.State → Nat)
    (stepRank : ∀ {s action t}, g.Step s action t → rank t < rank s)
    (cutSound : ∀ witness s, cutCheck witness s = true →
      Nonempty (g.Certificate winner goal s (rank s)))
    (n : Nat) (s : g.State) (i : Nat)
    (checked : check e winner goal cutCheck nodes n s i = true) :
    Nonempty (g.Certificate winner goal s (rank s)) := by
  classical
  induction n generalizing s i with
  | zero =>
      cases lookup : nodes[i]? with
      | none => simp [check, lookup] at checked
      | some node =>
          cases node with
          | terminal =>
              have leaf : e.leafOK goal s = true := by simpa [check, lookup] using checked
              obtain ⟨terminal, hasResult, good⟩ := e.leafOK_sound goal s leaf
              exact ⟨.stop terminal hasResult good⟩
          | cut witness => exact cutSound witness s (by simpa [check, lookup] using checked)
          | choose action indices => simp [check, lookup] at checked
          | respond indices => simp [check, lookup] at checked
          | respondAll indices => simp [check, lookup] at checked
  | succ n ih =>
      cases lookup : nodes[i]? with
      | none => simp [check, lookup] at checked
      | some node =>
          cases node with
          | terminal =>
              have leaf : e.leafOK goal s = true := by simpa [check, lookup] using checked
              obtain ⟨terminal, hasResult, good⟩ := e.leafOK_sound goal s leaf
              exact ⟨.stop terminal hasResult good⟩
          | cut witness => exact cutSound witness s (by simpa [check, lookup] using checked)
          | choose action indices =>
              obtain ⟨owner, enabled, children⟩ :
                  g.controller s = .player winner ∧ (!(e.successors s action).isEmpty) = true ∧
                  DagChecker.children (fun t j => check e winner goal cutCheck nodes n t j) i
                    (e.successors s action) indices = true := by
                simpa only [check, lookup, Bool.and_eq_true, decide_eq_true_eq] using checked
              obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
              have actual := (e.successors_correct s action target).mp member
              have positive := stepRank actual
              cases budgetEq : rank s with
              | zero => omega
              | succ budget =>
                  refine ⟨.choose owner action ⟨target, actual⟩ ?_⟩
                  intro t step
                  apply Classical.choice
                  obtain ⟨j, _, childChecked⟩ := DagChecker.children_sound _ i _ indices children
                    t ((e.successors_correct s action t).mpr step)
                  obtain ⟨child⟩ := ih t j childChecked
                  have decrease := stepRank step
                  exact ⟨child.weaken (by omega)⟩
          | respond indices =>
              obtain ⟨owner, enabled, children⟩ :
                  g.controller s ≠ .player winner ∧ (!(e.targets s).isEmpty) = true ∧
                  DagChecker.children (fun t j => check e winner goal cutCheck nodes n t j) i
                    (e.targets s) indices = true := by
                simpa only [check, lookup, Bool.and_eq_true, decide_eq_true_eq] using checked
              obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
              obtain ⟨action, actual⟩ := (e.mem_targets s target).mp member
              have positive := stepRank actual
              cases budgetEq : rank s with
              | zero => omega
              | succ budget =>
                  refine ⟨.respond owner ⟨action, target, actual⟩ ?_⟩
                  intro action t step
                  apply Classical.choice
                  obtain ⟨j, _, childChecked⟩ := DagChecker.children_sound _ i _ indices children
                    t ((e.mem_targets s t).mpr ⟨action, step⟩)
                  obtain ⟨child⟩ := ih t j childChecked
                  have decrease := stepRank step
                  exact ⟨child.weaken (by omega)⟩

          | respondAll indices =>
              obtain ⟨owner, enabled, children⟩ :
                  g.controller s ≠ .player winner ∧ (!(e.targets s).isEmpty) = true ∧
                  actionChildren e (fun t j => check e winner goal cutCheck nodes n t j) i
                    s (e.actions s) indices = true := by
                simpa only [check, lookup, Bool.and_eq_true, decide_eq_true_eq] using checked
              obtain ⟨target, member⟩ := Executable.not_isEmpty_exists _ enabled
              obtain ⟨action, actual⟩ := (e.mem_targets s target).mp member
              have positive := stepRank actual
              cases budgetEq : rank s with
              | zero => omega
              | succ budget =>
                  refine ⟨.respond owner ⟨action, target, actual⟩ ?_⟩
                  intro action t step
                  apply Classical.choice
                  obtain ⟨j, _, childChecked⟩ := actionChildren_sound e _ i s (e.actions s)
                    indices children action (e.actions_complete step) t step
                  obtain ⟨child⟩ := ih t j childChecked
                  have decrease := stepRank step
                  exact ⟨child.weaken (by omega)⟩

def verify (s : g.State) (root : Nat) : Bool :=
  check e winner goal cutCheck nodes nodes.size s root

theorem verify_sound (rank : g.State → Nat)
    (stepRank : ∀ {s action t}, g.Step s action t → rank t < rank s)
    (cutSound : ∀ witness s, cutCheck witness s = true →
      Nonempty (g.Certificate winner goal s (rank s)))
    (s : g.State) (root : Nat)
    (checked : verify e winner goal cutCheck nodes s root = true) :
    Nonempty (g.Certificate winner goal s (rank s)) :=
  check_sound e winner goal cutCheck nodes rank stepRank cutSound _ s root checked

#print axioms verify_sound
end GoFormal.GameSpec.RankedDagChecker
