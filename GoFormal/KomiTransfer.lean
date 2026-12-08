import GoFormal.Termination
import GoFormal.StrategyTransfer
import GoFormal.GameValue

/-! Changing komi preserves the full legal game tree, up to subtracting komi
from scored terminal outcomes. No strategy search or root-data check is used.
-/
namespace GoFormal

def Outcome.subtractKomi (komi2 : Int) : Outcome → Outcome
  | .scored margin => .scored (margin - komi2)
  | .resigned loser => .resigned loser
  | .draw => .draw
  | .noResult => .noResult

def Phase.subtractKomi (komi2 : Int) : Phase → Phase
  | .finished outcome => .finished (outcome.subtractKomi komi2)
  | .playing => .playing
  | .agreement => .agreement

def State.subtractKomi {rows cols : Nat} (komi2 : Int) (state : State rows cols) : State rows cols :=
  { state with phase := state.phase.subtractKomi komi2 }

namespace State
variable {rows cols : Nat}

@[simp] theorem subtractKomi_toMove (komi2 : Int) (state : State rows cols) :
    (state.subtractKomi komi2).toMove = state.toMove := rfl

@[simp] theorem subtractKomi_initial (komi2 : Int) :
    (State.initial : State rows cols).subtractKomi komi2 = State.initial := rfl

@[simp] theorem subtractKomi_inverse (komi2 : Int) (state : State rows cols) :
    (state.subtractKomi komi2).subtractKomi (-komi2) = state := by
  cases state with
  | mk board toMove history passes prisoners phase proposal =>
      cases phase with
      | playing => rfl
      | agreement => rfl
      | finished outcome =>
          cases outcome <;>
            simp [subtractKomi, Phase.subtractKomi, Outcome.subtractKomi]

theorem subtractKomi_injective (komi2 : Int) :
    Function.Injective (State.subtractKomi (rows := rows) (cols := cols) komi2) := by
  intro first second same
  have undo := congrArg (State.subtractKomi (-komi2)) same
  simpa using undo

private theorem advance_profile (komi2 : Int) (s : State rows cols)
    (b : Board rows cols) (prisoners : Prisoners) (pass : Bool) :
    s.advance (Rules.sanko komi2) b prisoners pass =
      if 2 ≤ (if pass then s.consecutivePasses + 1 else 0) then
        (s.pushed b prisoners pass).closePlay (Rules.sanko komi2)
      else s.pushed b prisoners pass := by
  cases pass <;> simp [advance, Rules.sanko, pushed]
  split <;> rfl

private theorem subtractKomi_pushed (komi2 : Int) (s : State rows cols)
    (b : Board rows cols) (prisoners : Prisoners) (pass : Bool) :
    (s.pushed b prisoners pass).subtractKomi komi2 =
      (s.subtractKomi komi2).pushed b prisoners pass := rfl

private theorem subtractKomi_closePlay (komi2 : Int) (s : State rows cols) :
    (s.closePlay Rules.sanko).subtractKomi komi2 =
      (s.subtractKomi komi2).closePlay (Rules.sanko komi2) := by
  simp [closePlay, Rules.sanko, subtractKomi, Phase.subtractKomi,
    Outcome.subtractKomi, margin2, rawScore]

private theorem subtractKomi_advance (komi2 : Int) (s : State rows cols)
    (b : Board rows cols) (prisoners : Prisoners) (pass : Bool) :
    (s.advance Rules.sanko b prisoners pass).subtractKomi komi2 =
      (s.subtractKomi komi2).advance (Rules.sanko komi2) b prisoners pass := by
  rw [advance_profile, advance_profile]
  change State.subtractKomi komi2
    (if 2 ≤ (if pass then s.consecutivePasses + 1 else 0) then
      (s.pushed b prisoners pass).closePlay Rules.sanko else s.pushed b prisoners pass) =
    if 2 ≤ (if pass then s.consecutivePasses + 1 else 0) then
      ((s.subtractKomi komi2).pushed b prisoners pass).closePlay (Rules.sanko komi2)
    else (s.subtractKomi komi2).pushed b prisoners pass
  by_cases ends : 2 ≤ (if pass then s.consecutivePasses + 1 else 0)
  · simp only [ends, ite_true]
    exact subtractKomi_closePlay komi2 (s.pushed b prisoners pass)
  · simp only [ends, ite_false]
    exact subtractKomi_pushed komi2 s b prisoners pass

/-- Same actions and same successor boards/history; only terminal scores shift. -/
theorem play_subtractKomi (komi2 : Int) (s : State rows cols) (move : Move rows cols) :
    (s.subtractKomi komi2).play? (Rules.sanko komi2) move =
      (s.play? Rules.sanko move).map (State.subtractKomi komi2) := by
  have phase : (s.subtractKomi komi2).phase = .playing ↔ s.phase = .playing := by
    cases h : s.phase <;> simp [subtractKomi, Phase.subtractKomi, h]
  by_cases playing : s.phase = .playing
  · have shifted : (s.subtractKomi komi2).phase = .playing := phase.mpr playing
    cases move with
    | resign =>
        simp [play?, playing, shifted, subtractKomi, Phase.subtractKomi, Outcome.subtractKomi]
    | pass =>
        simp only [play?, playing, shifted, ne_eq, not_true_eq_false, ite_false,
          Rules.sanko, reduceCtorEq, false_and]
        simp only [Bool.false_eq_true, ite_false, Option.map_some]
        exact congrArg some (subtractKomi_advance komi2 s s.board s.prisoners true).symm
    | place point =>
        have stone : (s.subtractKomi komi2).stoneResult? (Rules.sanko komi2) point =
            s.stoneResult? Rules.sanko point := rfl
        have repetition (b : Board rows cols) :
            (s.subtractKomi komi2).repetitionForbidden (Rules.sanko komi2) b s.toMove.other true ↔
              s.repetitionForbidden Rules.sanko b s.toMove.other true := Iff.rfl
        simp only [play?, playing, shifted, ne_eq, not_true_eq_false, ite_false, stone,
          subtractKomi_toMove]
        cases result : s.stoneResult? Rules.sanko point with
        | none => simp
        | some pair =>
            rcases pair with ⟨b, prisoners⟩
            simp only [repetition]
            change (if s.repetitionForbidden Rules.sanko b s.toMove.other true then none else
              some ((s.subtractKomi komi2).advance (Rules.sanko komi2) b prisoners false)) =
              (if s.repetitionForbidden Rules.sanko b s.toMove.other true then none else
                some (s.advance Rules.sanko b prisoners false)).map (State.subtractKomi komi2)
            split <;> simp only [Option.map_none, Option.map_some]
            exact congrArg some (subtractKomi_advance komi2 s b prisoners false).symm
  · have shifted : (s.subtractKomi komi2).phase ≠ .playing := fun h => playing (phase.mp h)
    simp [play?, playing, shifted]

#print axioms subtractKomi_inverse
#print axioms play_subtractKomi
end State
end GoFormal
