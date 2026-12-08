import GoFormal.Rules

namespace GoFormal

/-- Area scoring, positional superko, no suicide, exempt passes, two passes to
end and direct final-board scoring. `komi` is measured in points, zero by default.
Whole and half points convert exactly to the internal integer representation;
the denominator condition prevents rounding. Chinese 3.75 zi is 7.5 points. -/
abbrev Rules.areaPskNoSuicide (komi : ℚ := 0)
    (_halfPoints : (2 * komi).den = 1 := by norm_num) : Rules :=
  { komi2 := (2 * komi.num) / (komi.den : Int) }

#print axioms Rules.areaPskNoSuicide
end GoFormal
