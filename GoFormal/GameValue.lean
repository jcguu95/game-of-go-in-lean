import GoFormal.GoSemantics

namespace GoFormal

/-- Black has a strategy guaranteeing at least this margin (or White resigns),
from the specified state and under the specified direct-scoring rules. -/
def BlackCanGuarantee {rows cols : Nat} (rules : Rules)
    (state : State rows cols) (points : Int) : Prop :=
  ∃ (direct : rules.settlement = .scoreFinalBoard) (rank : Nat),
    Nonempty ((rules.playoutSpec direct rows cols).Certificate .black
      (Outcome.ThresholdWin .black (2 * points - 1)) state rank)

/-- White has a strategy limiting Black's scored margin to at most this value
(or Black resigns), under the specified rules and starting state. -/
def WhiteCanLimitTo {rows cols : Nat} (rules : Rules)
    (state : State rows cols) (points : Int) : Prop :=
  ∃ (direct : rules.settlement = .scoreFinalBoard) (rank : Nat),
    Nonempty ((rules.playoutSpec direct rows cols).Certificate .white
      (Outcome.ThresholdWin .white (2 * points + 1)) state rank)

/-- The optimal-play score difference, measured as Black minus White.
Black can force at least `value`; White can prevent a greater scored value. -/
def GameValue {rows cols : Nat} (rules : Rules)
    (state : State rows cols) (value : Int) : Prop :=
  BlackCanGuarantee rules state value ∧ WhiteCanLimitTo rules state value

/-- Interpret a terminating Black strategy certificate as a score guarantee. -/
theorem BlackCanGuarantee.of_certificate {rows cols : Nat} {rules : Rules}
    {state : State rows cols} {points : Int} {rank : Nat}
    (direct : rules.settlement = .scoreFinalBoard)
    (certificate : Nonempty ((rules.playoutSpec direct rows cols).Certificate .black
      (Outcome.ThresholdWin .black (2 * points - 1)) state rank)) :
    BlackCanGuarantee rules state points := ⟨direct, rank, certificate⟩

/-- Interpret a terminating White strategy certificate as an upper bound. -/
theorem WhiteCanLimitTo.of_certificate {rows cols : Nat} {rules : Rules}
    {state : State rows cols} {points : Int} {rank : Nat}
    (direct : rules.settlement = .scoreFinalBoard)
    (certificate : Nonempty ((rules.playoutSpec direct rows cols).Certificate .white
      (Outcome.ThresholdWin .white (2 * points + 1)) state rank)) :
    WhiteCanLimitTo rules state points := ⟨direct, rank, certificate⟩

#print axioms BlackCanGuarantee
#print axioms WhiteCanLimitTo
#print axioms GameValue
#print axioms BlackCanGuarantee.of_certificate
#print axioms WhiteCanLimitTo.of_certificate
end GoFormal
