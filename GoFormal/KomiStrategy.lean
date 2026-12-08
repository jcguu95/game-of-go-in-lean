import GoFormal.KomiTransfer
import GoFormal.GoGameResult

namespace GoFormal
open GameSpec

private theorem threshold_subtractKomi (player : Color) (threshold komi2 : Int)
    (result : Outcome) (good : Outcome.ThresholdWin player threshold result) :
    Outcome.ThresholdWin player (threshold - komi2) (result.subtractKomi komi2) := by
  cases result <;> cases player <;>
    simp_all [Outcome.ThresholdWin, Outcome.subtractKomi] <;> omega

/-- Transfer every branch of a bounded strategy to the actual rules with komi.
The terminal-state relabelling is proved compatible with the Go transition. -/
theorem strategy_with_komi {rows cols : Nat} {player : Color} {threshold : Int}
    {state : State rows cols} {rank : Nat} (komi2 : Int)
    (certificate : (Rules.sanko.playoutSpec rfl rows cols).Certificate player
      (Outcome.ThresholdWin player threshold) state rank) :
    Nonempty (((Rules.sanko komi2).playoutSpec rfl rows cols).Certificate player
      (Outcome.ThresholdWin player (threshold - komi2)) (state.subtractKomi komi2) rank) := by
  let simulation : StrategySimulation (Rules.sanko.playoutSpec rfl rows cols)
      ((Rules.sanko komi2).playoutSpec rfl rows cols) player
      (Outcome.ThresholdWin player threshold) (Outcome.ThresholdWin player (threshold - komi2)) := {
    Related := fun source target => target = source.subtractKomi komi2
    owner := by intro source target related; subst target; rfl
    terminal := by
      intro source target related terminal hasResult good
      subst target
      obtain ⟨result, actual⟩ := hasResult
      change source.phase = .finished result at actual
      have shifted : (source.subtractKomi komi2).phase =
          .finished (result.subtractKomi komi2) := by
        simp [State.subtractKomi, Phase.subtractKomi, actual]
      refine ⟨⟨_, shifted⟩, ⟨_, shifted⟩, ?_⟩
      intro other otherActual
      have equal : other = result.subtractKomi komi2 :=
        Phase.finished.inj (otherActual.symm.trans shifted)
      rw [equal]
      exact threshold_subtractKomi player threshold komi2 result (good result actual)
    choose := by
      intro source target action related owner enabled
      subst target
      obtain ⟨next, step⟩ := enabled
      have shifted : (source.subtractKomi komi2).play? (Rules.sanko komi2) action =
          some (next.subtractKomi komi2) := by
        rw [State.play_subtractKomi, step]
        rfl
      refine ⟨action, ⟨_, shifted⟩, ?_⟩
      intro other otherStep
      exact ⟨next, step, (Option.some.inj (shifted.symm.trans otherStep)).symm⟩
    respond := by
      intro source target other action related owner targetStep
      subst target
      change (source.subtractKomi komi2).play? (Rules.sanko komi2) action = some other at targetStep
      rw [State.play_subtractKomi] at targetStep
      cases sourceStep : source.play? Rules.sanko action with
      | none => rw [sourceStep] at targetStep; cases targetStep
      | some next =>
          rw [sourceStep] at targetStep
          exact ⟨action, next, sourceStep, (Option.some.inj targetStep).symm⟩
    progress := by
      intro source target related enabled
      subst target
      obtain ⟨action, next, step⟩ := enabled
      refine ⟨action, next.subtractKomi komi2, ?_⟩
      change (source.subtractKomi komi2).play? (Rules.sanko komi2) action = _
      rw [State.play_subtractKomi, step]
      rfl }
  exact certificate.transfer simulation rfl

theorem BlackCanGuarantee.with_komi {rows cols : Nat} {state : State rows cols}
    {points : Int} (komi : Int) (bound : BlackCanGuarantee Rules.sanko state points) :
    BlackCanGuarantee (Rules.sanko (2 * komi)) (state.subtractKomi (2 * komi)) (points - komi) := by
  obtain ⟨_, rank, ⟨certificate⟩⟩ := bound
  have shifted := strategy_with_komi (2 * komi) certificate
  have threshold : 2 * points - 1 - 2 * komi = 2 * (points - komi) - 1 := by ring
  rw [threshold] at shifted
  exact ⟨rfl, rank, shifted⟩

theorem WhiteCanLimitTo.with_komi {rows cols : Nat} {state : State rows cols}
    {points : Int} (komi : Int) (bound : WhiteCanLimitTo Rules.sanko state points) :
    WhiteCanLimitTo (Rules.sanko (2 * komi)) (state.subtractKomi (2 * komi)) (points - komi) := by
  obtain ⟨_, rank, ⟨certificate⟩⟩ := bound
  have shifted := strategy_with_komi (2 * komi) certificate
  have threshold : 2 * points + 1 - 2 * komi = 2 * (points - komi) + 1 := by ring
  rw [threshold] at shifted
  exact ⟨rfl, rank, shifted⟩

theorem BlackCanGuarantee.initial_with_komi {rows cols : Nat} {points : Int}
    (komi : Int) (bound : BlackCanGuarantee Rules.sanko (State.initial : State rows cols) points) :
    BlackCanGuarantee (Rules.sanko (2 * komi)) (State.initial : State rows cols) (points - komi) := by
  simpa only [State.subtractKomi_initial] using bound.with_komi komi

theorem WhiteCanLimitTo.initial_with_komi {rows cols : Nat} {points : Int}
    (komi : Int) (bound : WhiteCanLimitTo Rules.sanko (State.initial : State rows cols) points) :
    WhiteCanLimitTo (Rules.sanko (2 * komi)) (State.initial : State rows cols) (points - komi) := by
  simpa only [State.subtractKomi_initial] using bound.with_komi komi

/-- A strategy guaranteeing `points` becomes nonlosing with exactly that komi. -/
theorem BlackCanAvoidLosing.of_compensated_strategy {rows cols : Nat} {points : Int} {rank : Nat}
    (strategy : Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black (2 * points - 1)) (State.initial : State rows cols) rank)) :
    BlackCanAvoidLosing (Rules.sanko (2 * points)) (State.initial : State rows cols) := by
  apply BlackCanGuarantee.zero_is_nonlosing
  simpa only [sub_self] using BlackCanGuarantee.initial_with_komi points
    (BlackCanGuarantee.of_certificate (points := points) rfl strategy)

/-- An upper score bound becomes nonlosing for White after equal compensation. -/
theorem WhiteCanAvoidLosing.of_compensated_bound {rows cols : Nat} {points : Int}
    (bound : WhiteCanLimitTo Rules.sanko (State.initial : State rows cols) points) :
    WhiteCanAvoidLosing (Rules.sanko (2 * points)) (State.initial : State rows cols) := by
  apply WhiteCanLimitTo.zero_is_nonlosing
  simpa only [sub_self] using WhiteCanLimitTo.initial_with_komi points bound

#print axioms strategy_with_komi
#print axioms BlackCanGuarantee.with_komi
#print axioms WhiteCanLimitTo.with_komi
#print axioms BlackCanGuarantee.initial_with_komi
#print axioms WhiteCanLimitTo.initial_with_komi
#print axioms BlackCanAvoidLosing.of_compensated_strategy
#print axioms WhiteCanAvoidLosing.of_compensated_bound
end GoFormal
