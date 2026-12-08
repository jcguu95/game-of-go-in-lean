import GoFormal.FiveByFiveValue
import GoFormal.GoGameResult
import GoFormal.KomiStrategy

/-! Reader-facing 5×5 result: with 25 points of komi, both players can avoid
losing. The concrete root-strategy existence premise remains explicit.
-/
namespace GoFormal.FiveByFive

abbrev drawRules : Rules := Rules.areaPskNoSuicide (komi := 25)

/-- Build the continuation, attach the central opening, and compensate its
25-point guarantee by the 25-point komi. -/
theorem black_can_avoid_losing (strategy_exists : VerifiedStrategyExists) :
    BlackCanAvoidLosing drawRules initialPosition := by
  obtain ⟨tree⟩ := strategy_exists
  have continuation := strategy_after_opening_of_verified_tree tree
  have strategy := attach_central_opening tree continuation
  exact BlackCanAvoidLosing.of_compensated_strategy (points := 25) strategy

/-- The board has only 25 points of area, exactly cancelled by the 25-point komi. -/
theorem white_can_avoid_losing : WhiteCanAvoidLosing drawRules initialPosition :=
  WhiteCanAvoidLosing.of_compensated_bound white_upper_bound

/-- Under area scoring, PSK, no suicide and 25 points of komi, the empty 5×5
game is a draw under optimal play, conditional on a verified complete strategy.
The premise is not discharged by the completed static-leaf campaign. -/
theorem draw_of_verified_strategy (strategy_exists : VerifiedStrategyExists) :
    GameResult
      (rules := Rules.areaPskNoSuicide (komi := 25))
      (state := (State.initial : State 5 5))
      (result := .draw) :=
  GameResult.draw_of_nonlosing
    (black_can_avoid_losing strategy_exists)
    white_can_avoid_losing

#print axioms black_can_avoid_losing
#print axioms white_can_avoid_losing
#print axioms draw_of_verified_strategy
end GoFormal.FiveByFive
