import GoFormal.CertificateBudget
import GoFormal.Termination
import GoFormal.ScoreBounds
import GoFormal.StrategyBounds

namespace GoFormal

def areaUpperKomi2 (rows cols : Nat) : Int := 2 * (rows * cols : Nat) + 1
abbrev AreaUpperGoal (rows cols : Nat) := Outcome.ThresholdWin .white (areaUpperKomi2 rows cols)

theorem area_upper_scored {rows cols : Nat} (b : Board rows cols) (p : Prisoners) :
    AreaUpperGoal rows cols (.scored (margin2 Rules.sanko b p)) := by
  have bound := (area_margin_bounds Rules.sanko rfl b p ∅).2
  have zeroKomi : (Rules.sanko).komi2 = 0 := rfl
  rw [zeroKomi, sub_zero] at bound
  change margin2 Rules.sanko b p < areaUpperKomi2 rows cols
  unfold areaUpperKomi2
  omega

namespace State
variable {rows cols : Nat}

private def UpperSafe (s : State rows cols) : Prop :=
  s.phase = .playing ∨ ∃ o, s.phase = .finished o ∧ AreaUpperGoal rows cols o

/-- Every Black move and every White pass preserves the honest area upper goal. -/
private theorem upper_safe_step {s t : State rows cols} {m : Move rows cols}
    (playing : s.phase = .playing) (step : s.play? Rules.sanko m = some t)
    (noWhiteResign : m = .resign → s.toMove = .black) : UpperSafe t := by
  cases m with
  | place p =>
      obtain ⟨_, b, prisoners, target, _⟩ := stone_step_facts step
      rw [target]
      exact Or.inl playing
  | pass =>
      have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
        simpa [play?, playing, Rules.sanko] using step
      rw [← generated, advance_pass_sanko]
      by_cases ends : 2 ≤ s.consecutivePasses + 1
      · rw [ite_eq_left ends]
        exact Or.inr ⟨.scored (margin2 Rules.sanko s.board s.prisoners), rfl,
          area_upper_scored s.board s.prisoners⟩
      · rw [ite_eq_right ends]
        exact Or.inl playing
  | resign =>
      have black := noWhiteResign rfl
      simp [play?, playing] at step
      rw [← step]
      refine Or.inr ⟨.resigned s.toMove, rfl, ?_⟩
      simp [AreaUpperGoal, Outcome.ThresholdWin, black, Color.other]

/-- White can always pass and force termination with a margin no greater than
board area, or receive Black's resignation. The proof never enumerates boards. -/
theorem area_upper_certificate (s : State rows cols) (playing : s.phase = .playing) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
      .white (AreaUpperGoal rows cols) s s.terminationRank) := by
  classical
  have general : ∀ n (s : State rows cols), s.terminationRank = n → UpperSafe s →
      Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
        .white (AreaUpperGoal rows cols) s n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s rank safe
        rcases safe with playing | ⟨o, finished, good⟩
        · have positive := s.terminationRank_pos playing
          cases n with
          | zero => omega
          | succ n =>
              have next {m : Move rows cols} {t : State rows cols}
                  (step : s.play? Rules.sanko m = some t)
                  (allowed : m = .resign → s.toMove = .black) :
                  Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
                    .white (AreaUpperGoal rows cols) t n) := by
                have progress := sanko_step_rank_lt step
                obtain ⟨cert⟩ := ih t.terminationRank (by omega) t rfl
                  (upper_safe_step playing step allowed)
                exact ⟨cert.weaken (by omega)⟩
              have passStep : s.play? Rules.sanko .pass =
                  some (s.advance Rules.sanko s.board s.prisoners true) := by
                simp [play?, playing, Rules.sanko]
              cases color : s.toMove with
              | black =>
                  refine ⟨.respond (by simp [color]) ⟨.pass, _, passStep⟩ ?_⟩
                  intro m t step
                  exact Classical.choice (next step (fun _ => color))
              | white =>
                  refine ⟨.choose (by simp [color]) .pass ⟨_, passStep⟩ ?_⟩
                  intro t step
                  exact Classical.choice (next step (by intro impossible; cases impossible))
        · refine ⟨.stop ⟨o, finished⟩ ⟨o, finished⟩ ?_⟩
          intro other result
          have equal : other = o := Phase.finished.inj (result.symm.trans finished)
          simpa [equal] using good
  exact general s.terminationRank s rfl (Or.inl playing)

end State

/-- The complete White upper strategy needed for the paper's 5×5 value claim.
The Black 24.5-point strategy is a separate obligation. -/
theorem five_five_white_upper : ∃ n,
    Nonempty ((Rules.sanko.playoutSpec rfl 5 5).Certificate .white
      (Outcome.ThresholdWin .white 51) (State.initial : State 5 5) n) :=
  ⟨_, State.area_upper_certificate (State.initial : State 5 5) rfl⟩

#print axioms State.area_upper_certificate
#print axioms five_five_white_upper
end GoFormal
