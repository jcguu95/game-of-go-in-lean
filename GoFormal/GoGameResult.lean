import GoFormal.GameResult
import GoFormal.GameValue

/-! Go is an instance of the abstract game-result interface. Rules.playoutSpec
already supplies the generic arena, including proved terminal-state obligations.
The adapter below interprets its terminal outcomes without treating no-result
as a draw. -/
namespace GoFormal

def goResultModel : ResultModel Outcome where
  won := fun player outcome => Outcome.Wins player outcome
  drawn := fun outcome => match outcome with
    | .scored margin => margin = 0
    | .draw => True
    | .resigned _ | .noResult => False
  exclusive := by
    intro result black white
    cases result with
    | scored margin => simp only [Outcome.Wins, Outcome.ThresholdWin] at black white; omega
    | resigned loser => cases loser <;> simp [Outcome.Wins, Outcome.ThresholdWin, Color.other] at black white
    | draw => simp [Outcome.Wins, Outcome.ThresholdWin] at black
    | noResult => simp [Outcome.Wins, Outcome.ThresholdWin] at black
  win_not_draw := by
    intro player result won drawn
    cases result <;> cases player <;>
      simp_all [Outcome.Wins, Outcome.ThresholdWin]

/-- Reader-facing Go result, with the rules and initial position explicit. -/
def GameResult {rows cols : Nat} (rules : Rules) (state : State rows cols)
    (result : Verdict) : Prop :=
  ∃ direct : rules.settlement = .scoreFinalBoard,
    GameSpec.GameResult (rules.playoutSpec direct rows cols) goResultModel state result

/-- A terminating strategy that wins or draws against every opposing response. -/
def CanAvoidLosing {rows cols : Nat} (player : Color) (rules : Rules)
    (state : State rows cols) : Prop :=
  ∃ (direct : rules.settlement = .scoreFinalBoard) (rank : Nat),
    Nonempty ((rules.playoutSpec direct rows cols).Certificate player
      (goResultModel.nonlosing player) state rank)

abbrev BlackCanAvoidLosing {rows cols : Nat} (rules : Rules) (state : State rows cols) : Prop :=
  CanAvoidLosing .black rules state

abbrev WhiteCanAvoidLosing {rows cols : Nat} (rules : Rules) (state : State rows cols) : Prop :=
  CanAvoidLosing .white rules state

/-- A draw is witnessed by Black's and White's independent nonlosing strategies. -/
theorem GameResult.draw_of_nonlosing {rows cols : Nat} {rules : Rules}
    {state : State rows cols} (black : BlackCanAvoidLosing rules state)
    (white : WhiteCanAvoidLosing rules state) : GameResult rules state .draw := by
  obtain ⟨direct, blackRank, black⟩ := black
  obtain ⟨_, whiteRank, white⟩ := white
  exact ⟨direct, ⟨blackRank, black⟩, ⟨whiteRank, white⟩⟩

private theorem threshold_nonlosing (player : Color) (result : Outcome) :
    Outcome.ThresholdWin player (if player = .black then -1 else 1) result →
    goResultModel.nonlosing player result := by
  intro good
  cases result with
  | scored margin =>
      cases player <;>
        simp only [Outcome.ThresholdWin, ResultModel.nonlosing, goResultModel, Outcome.Wins,
          reduceCtorEq, ite_true, ite_false] at * <;> omega
  | resigned loser =>
      exact Or.inl good
  | draw => simp [Outcome.ThresholdWin] at good
  | noResult => simp [Outcome.ThresholdWin] at good

theorem BlackCanGuarantee.zero_is_nonlosing {rows cols : Nat} {rules : Rules}
    {state : State rows cols} (bound : BlackCanGuarantee rules state 0) :
    BlackCanAvoidLosing rules state := by
  obtain ⟨direct, rank, ⟨certificate⟩⟩ := bound
  exact ⟨direct, rank, ⟨certificate.relax_goal (threshold_nonlosing .black)⟩⟩

theorem WhiteCanLimitTo.zero_is_nonlosing {rows cols : Nat} {rules : Rules}
    {state : State rows cols} (bound : WhiteCanLimitTo rules state 0) :
    WhiteCanAvoidLosing rules state := by
  obtain ⟨direct, rank, ⟨certificate⟩⟩ := bound
  exact ⟨direct, rank, ⟨certificate.relax_goal (threshold_nonlosing .white)⟩⟩

/-- A zero optimal-play score supplies both nonlosing strategies in the
abstract result interface. No enumeration or determinacy assumption is used. -/
theorem GameValue.zero_is_draw {rows cols : Nat} {rules : Rules}
    {state : State rows cols} (value : GameValue rules state 0) :
    GameResult rules state .draw := by
  exact GameResult.draw_of_nonlosing
    (BlackCanGuarantee.zero_is_nonlosing value.1)
    (WhiteCanLimitTo.zero_is_nonlosing value.2)

#print axioms goResultModel
#print axioms GameResult
#print axioms GameValue.zero_is_draw
#print axioms CanAvoidLosing
#print axioms GameResult.draw_of_nonlosing
#print axioms BlackCanGuarantee.zero_is_nonlosing
#print axioms WhiteCanLimitTo.zero_is_nonlosing
end GoFormal
