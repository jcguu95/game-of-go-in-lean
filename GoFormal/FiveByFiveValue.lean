import GoFormal.GameValue
import GoFormal.FiveByFive

/-! Concrete five-by-five score bounds, separate from reusable Go semantics
and the generic game-value definition. The root-existence premise remains open.
-/
namespace GoFormal.FiveByFive

abbrev rules : Rules := Rules.areaPskNoSuicide (komi := 0)
abbrev initialPosition : State 5 5 := State.initial


theorem black_lower_bound (strategy_exists : VerifiedStrategyExists) :
    BlackCanGuarantee (Rules.areaPskNoSuicide (komi := 0))
      (State.initial : State 5 5) 25 := by
  obtain ⟨tree⟩ := strategy_exists
  exact BlackCanGuarantee.of_certificate rfl
    (initial_black_strategy_of_verified_tree tree)

theorem white_upper_bound :
    WhiteCanLimitTo (Rules.areaPskNoSuicide (komi := 0))
      (State.initial : State 5 5) 25 := by
  exact WhiteCanLimitTo.of_certificate rfl
    (State.area_upper_certificate (State.initial : State 5 5) rfl)

/-- Given a verified complete strategy, Black can guarantee 25 points and
White can limit Black to 25: the optimal-play value is exactly Black +25. -/
theorem black_wins_by_25_of_verified_strategy (strategy_exists : VerifiedStrategyExists) :
    BlackCanGuarantee (Rules.areaPskNoSuicide (komi := 0))
      (State.initial : State 5 5) 25 ∧
    WhiteCanLimitTo (Rules.areaPskNoSuicide (komi := 0))
      (State.initial : State 5 5) 25 :=
  ⟨black_lower_bound strategy_exists, white_upper_bound⟩

/-- Combine the nontrivial Black strategy construction with White's area bound. -/
theorem value_of_verified_strategy (strategy_exists : VerifiedStrategyExists) :
    GameValue rules initialPosition 25 :=
  ⟨black_lower_bound strategy_exists, white_upper_bound⟩

#print axioms value_of_verified_strategy
#print axioms black_lower_bound
#print axioms white_upper_bound
#print axioms black_wins_by_25_of_verified_strategy
end GoFormal.FiveByFive
