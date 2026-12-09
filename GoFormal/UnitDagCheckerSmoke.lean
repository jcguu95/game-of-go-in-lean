import GoFormal.UnitDagChecker
import Lean.Elab.Tactic.Decide

/-! A complete two-state game: independent local equalities assemble a strategy.
Rejecting a wrong successor tests the exact-state boundary, not just coverage. -/
namespace GoFormal.GameSpec.UnitDagCheckerSmoke
open UnitDagChecker

abbrev game : GameSpec where
  State := Bool
  Action := Unit
  Result := Unit
  controller _ := .player .black
  Step s _ t := s = true ∧ t = false
  Terminal s := s = false
  ResultAt s _ := s = false
  terminal_no_step := by intro s action t terminal step; simp [terminal] at step
  result_terminal := fun result => result

def backend : game.Executable where
  actions _ := [()]
  successors s _ := if s then [false] else []
  actions_complete := by intro s action t step; cases action; simp
  successors_correct := by intro s action t; cases s <;> cases t <;> simp [game]
  terminal s := !s
  terminal_correct := by intro s; cases s <;> simp [game]
  results s := if s then [] else [()]
  results_correct := by intro s result; cases s <;> cases result <;> simp [game]

private def entries : Array (Entry Bool Unit Empty) :=
  #[⟨false, .terminal⟩, ⟨true, .choose () [0]⟩]

private def cut (_ : Empty) (_ : Bool) : Bool := false
abbrev goal (_ : Unit) : Prop := True
private def rank (s : Bool) : Nat := if s then 1 else 0

private theorem checked : checkRange backend .black goal cut entries 0 2 = true := by
  native_decide

private theorem valid : AllValid backend .black goal cut entries := by
  apply ranges_valid backend .black goal cut entries [(0, 2)]
  · intro i entry lookup
    have bound : i < entries.size := by
      by_contra outside
      have missing : entries[i]? = none := by
        simp [show ¬ i < entries.size from by omega]
      rw [missing] at lookup
      cases lookup
    exact ⟨0, 2, by simp, by omega, by simpa [entries] using bound⟩
  · intro start count member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩
    exact checked

theorem assembled : Nonempty (game.Certificate .black goal true 1) := by
  have decrease : ∀ {s action t}, game.Step s action t → rank t < rank s := by
    intro s action t step
    rcases step with ⟨rfl, rfl⟩
    decide
  exact all_sound backend .black goal cut entries rank decrease
    (by intro witness; exact Empty.elim witness) valid 1 ⟨true, .choose () [0]⟩ rfl

private def wrong : Array (Entry Bool Unit Empty) :=
  #[⟨true, .terminal⟩, ⟨true, .choose () [0]⟩]

theorem wrong_successor_rejected : checkRange backend .black goal cut wrong 1 1 = false := by
  native_decide

#print axioms assembled
end GoFormal.GameSpec.UnitDagCheckerSmoke
