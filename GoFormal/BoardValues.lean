import GoFormal.StrategyBounds
import GoFormal.ImportedCertificates
import GoFormal.ScoreBounds

namespace GoFormal

/-- Two complete, terminating strategy bounds for the canonical zero-komi game.
The value is in points; the objectives compare twice the signed Black margin. -/
def SankoScoreBracket {rows cols : Nat} (s : State rows cols) (value : Int) : Prop :=
  (∃ n, Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
    .black (Outcome.ThresholdWin .black (2 * value - 1)) s n)) ∧
  (∃ n, Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
    .white (Outcome.ThresholdWin .white (2 * value + 1)) s n))

private theorem threshold_disjoint (threshold : Int) (o : Outcome) :
    Outcome.ThresholdWin .black threshold o →
    Outcome.ThresholdWin .white threshold o → False := by
  cases o with
  | scored margin => simp only [Outcome.ThresholdWin]; omega
  | resigned loser => cases loser <;> simp [Outcome.ThresholdWin, Color.other]
  | draw => simp [Outcome.ThresholdWin]
  | noResult => simp [Outcome.ThresholdWin]

/-- The upper certificate excludes any stricter Black certificate. -/
theorem SankoScoreBracket.excludes_black {rows cols : Nat} {s : State rows cols} {value : Int}
    (bounds : SankoScoreBracket s value) (n : Nat) :
    ¬ Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
      .black (Outcome.ThresholdWin .black (2 * value + 1)) s n) := by
  rintro ⟨black⟩
  obtain ⟨_, ⟨white⟩⟩ := bounds.2
  exact black.incompatible _ (by decide) (threshold_disjoint _) white

/-- The lower certificate excludes any stricter White certificate. -/
theorem SankoScoreBracket.excludes_white {rows cols : Nat} {s : State rows cols} {value : Int}
    (bounds : SankoScoreBracket s value) (n : Nat) :
    ¬ Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate
      .white (Outcome.ThresholdWin .white (2 * value - 1)) s n) := by
  rintro ⟨white⟩
  obtain ⟨_, ⟨black⟩⟩ := bounds.1
  exact black.incompatible _ (by decide) (threshold_disjoint _) white

/-- Opposing certified bounds admit a common terminal result equal to the value;
resignation, draw and missing results cannot supply this witness. -/
theorem SankoScoreBracket.has_exact_result {rows cols : Nat} {s : State rows cols} {value : Int}
    (bounds : SankoScoreBracket s value) :
    ∃ t : State rows cols, t.phase = .finished (.scored (2 * value)) := by
  obtain ⟨_, ⟨black⟩⟩ := bounds.1
  obtain ⟨_, ⟨white⟩⟩ := bounds.2
  obtain ⟨t, o, result, lo, hi⟩ := black.compatible _ (by decide) white
  cases o with
  | scored margin =>
      have equal : margin = 2 * value := by
        simp only [Outcome.ThresholdWin] at lo hi
        omega
      subst margin
      exact ⟨t, result⟩
  | resigned loser => cases loser <;> simp [Outcome.ThresholdWin, Color.other] at lo hi
  | draw => simp [Outcome.ThresholdWin] at lo
  | noResult => simp [Outcome.ThresholdWin] at lo

open ImportedCertificates

theorem one_one_score : SankoScoreBracket (State.initial : State 1 1) 0 :=
  ⟨⟨_, one_one_black_strategy⟩, ⟨_, one_one_white_strategy⟩⟩

theorem one_two_score : SankoScoreBracket (State.initial : State 1 2) 0 :=
  ⟨⟨_, one_two_black_strategy⟩, ⟨_, one_two_white_strategy⟩⟩

theorem one_three_score : SankoScoreBracket (State.initial : State 1 3) 3 :=
  ⟨⟨_, one_three_black_strategy⟩, ⟨_, one_three_white_strategy⟩⟩

#print axioms SankoScoreBracket.excludes_black
#print axioms SankoScoreBracket.has_exact_result
#print axioms one_one_score
#print axioms one_two_score
#print axioms one_three_score
end GoFormal
