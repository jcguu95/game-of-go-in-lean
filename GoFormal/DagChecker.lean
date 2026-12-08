import GoFormal.Executable

/-! Raw DAG nodes are untrusted data. Branch indices follow the exact order of
successors produced by the certified backend. Every reference must point to an
earlier node, and complete coverage is checked, including duplicate successors.
No hash equality, external score, or external legality assertion is trusted. -/
namespace GoFormal
universe u v w
namespace GameSpec

inductive DagNode (Action : Type v) where
  | leaf
  | choose (action : Action) (children : List Nat)
  | respond (children : List Nat)
  deriving Repr, Inhabited

namespace DagChecker

/-- Exact positional branch coverage, rejecting missing and surplus indices. -/
def children {State : Type u} (test : State → Nat → Bool) (parent : Nat) :
    List State → List Nat → Bool
  | [], [] => true
  | s :: states, j :: indices =>
      decide (j < parent) && (test s j && children test parent states indices)
  | _, _ => false

theorem children_sound {State : Type u} (test : State → Nat → Bool) (parent : Nat)
    (states : List State) (indices : List Nat) (h : children test parent states indices = true) :
    ∀ s ∈ states, ∃ j, j < parent ∧ test s j = true := by
  induction states generalizing indices with
  | nil => simp
  | cons t states ih =>
      cases indices with
      | nil => simp [children] at h
      | cons j indices =>
          obtain ⟨lower, head, tail⟩ := by
            simpa only [children, Bool.and_eq_true, decide_eq_true_eq] using h
          intro s hs
          rcases List.mem_cons.mp hs with equal | member
          · subst s; exact ⟨j, lower, head⟩
          · exact ih indices tail s member

variable {g : GameSpec.{u, v, w}} (e : g.Executable) (winner : Color)
    (goal : g.Result → Prop) [DecidablePred goal] (nodes : Array (DagNode g.Action))

def check : Nat → g.State → Nat → Bool
  | 0, s, i => match nodes[i]? with
      | some .leaf => e.leafOK goal s
      | _ => false
  | n + 1, s, i => match nodes[i]? with
      | none => false
      | some .leaf => e.leafOK goal s
      | some (.choose m indices) =>
          decide (g.controller s = .player winner) &&
          (!(e.successors s m).isEmpty &&
            children (fun t j => check n t j) i (e.successors s m) indices)
      | some (.respond indices) =>
          decide (g.controller s ≠ .player winner) &&
          (!(e.targets s).isEmpty &&
            children (fun t j => check n t j) i (e.targets s) indices)

theorem check_sound (n : Nat) (s : g.State) (i : Nat)
    (h : check e winner goal nodes n s i = true) :
    Nonempty (g.Certificate winner goal s n) := by
  classical
  induction n generalizing s i with
  | zero =>
      cases lookup : nodes[i]? with
      | none => simp [check, lookup] at h
      | some node =>
          cases node with
          | leaf =>
              have leaf : e.leafOK goal s = true := by simpa [check, lookup] using h
              obtain ⟨terminal, hasResult, good⟩ := e.leafOK_sound goal s leaf
              exact ⟨.stop terminal hasResult good⟩
          | choose m indices => simp [check, lookup] at h
          | respond indices => simp [check, lookup] at h
  | succ n ih =>
      cases lookup : nodes[i]? with
      | none => simp [check, lookup] at h
      | some node =>
          cases node with
          | leaf =>
              have leaf : e.leafOK goal s = true := by simpa [check, lookup] using h
              obtain ⟨terminal, hasResult, good⟩ := e.leafOK_sound goal s leaf
              exact ⟨.stop terminal hasResult good⟩
          | choose m indices =>
              have parts : g.controller s = .player winner ∧
                  (!(e.successors s m).isEmpty) = true ∧
                  children (fun t j => check e winner goal nodes n t j) i
                    (e.successors s m) indices = true := by
                simpa only [check, lookup, Bool.and_eq_true, decide_eq_true_eq] using h
              obtain ⟨t, member⟩ := Executable.not_isEmpty_exists _ parts.2.1
              refine ⟨.choose parts.1 m ⟨t, (e.successors_correct s m t).mp member⟩ ?_⟩
              intro t step
              exact Classical.choice (by
                obtain ⟨j, _, checked⟩ := children_sound _ i _ indices parts.2.2 t
                  ((e.successors_correct s m t).mpr step)
                exact ih t j checked)
          | respond indices =>
              have parts : g.controller s ≠ .player winner ∧
                  (!(e.targets s).isEmpty) = true ∧
                  children (fun t j => check e winner goal nodes n t j) i
                    (e.targets s) indices = true := by
                simpa only [check, lookup, Bool.and_eq_true, decide_eq_true_eq] using h
              obtain ⟨t, member⟩ := Executable.not_isEmpty_exists _ parts.2.1
              obtain ⟨m, step⟩ := (e.mem_targets s t).mp member
              refine ⟨.respond parts.1 ⟨m, t, step⟩ ?_⟩
              intro m t step
              exact Classical.choice (by
                obtain ⟨j, _, checked⟩ := children_sound _ i _ indices parts.2.2 t
                  ((e.mem_targets s t).mpr ⟨m, step⟩)
                exact ih t j checked)

/-- The table size is a safe public budget for a backward-reference DAG. -/
def verify (s : g.State) (root : Nat) : Bool := check e winner goal nodes nodes.size s root

theorem verify_sound (s : g.State) (root : Nat)
    (h : verify e winner goal nodes s root = true) :
    Nonempty (g.Certificate winner goal s nodes.size) := check_sound e winner goal nodes _ s root h

end DagChecker
end GameSpec
end GoFormal
