import GoFormal.SankoCheckedFrameRows
import GoFormal.SankoOpening
import GoFormal.BoardValues
import GoFormal.AreaUpperStrategy

/-! The final small connection, conditional on an actually accepted root.
No dataset or empty-board Black strategy is asserted by this module. -/
namespace GoFormal.SankoInitialRoot
open HistoryFilter SankoCheckedFrameRows
variable {rows cols : Nat}

def OpeningConditions (d : Description rows cols) (hash : Board rows cols → Nat)
    (p : Point rows cols) : Prop :=
  d.frame.board = (SankoOpening.target p).board ∧
  d.frame.toMove = (SankoOpening.target p).toMove ∧
  d.frame.passes = (SankoOpening.target p).consecutivePasses ∧
  d.allowed hash (Board.empty : Board rows cols) ∧
  requiredCovered [] d.required Board.empty (SankoOpening.target p).board = true ∧
  d.allowed hash (SankoOpening.target p).board

instance (d : Description rows cols) (hash : Board rows cols → Nat) (p : Point rows cols) :
    Decidable (OpeningConditions d hash p) := by
  unfold OpeningConditions
  infer_instance

def checkOpening (d : Description rows cols) (hash : Board rows cols → Nat)
    (p : Point rows cols) : Bool := decide (OpeningConditions d hash p)

theorem checkOpening_correct (d : Description rows cols) (hash : Board rows cols → Nat)
    (p : Point rows cols) : checkOpening d hash p = true ↔ OpeningConditions d hash p := by
  simp only [checkOpening, decide_eq_true_eq]

theorem lower_after_opening {d : Description rows cols} {hash : Board rows cols → Nat}
    {p q : Point rows cols} {threshold : Int}
    (adjacent : Adjacent p q) (family : d.Family hash threshold)
    (checked : checkOpening d hash p = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black threshold) (State.initial : State rows cols)
      (State.initial : State rows cols).terminationRank) := by
  obtain ⟨board, turn, passes, emptyAllowed, coverage, newAllowed⟩ :=
    (checkOpening_correct d hash p).mp checked
  have step := SankoOpening.initial_place_step adjacent
  have frameFacts : d.frame.Matches (SankoOpening.target p) :=
    ⟨board.symm, turn.symm, passes.symm, (State.sanko_stone_facts step).phase⟩
  have initialContract := State.initial_history_contract emptyAllowed
  have requiredCoverage :=
    (requiredCovered_correct [] d.required Board.empty (SankoOpening.target p).board).mp coverage
  have contract := State.history_contract_sanko_step rfl initialContract step requiredCoverage
    (fun _ allowed => allowed) newAllowed
  exact SankoOpening.lift_after_opening adjacent threshold
    (family (SankoOpening.target p)
      ⟨⟨frameFacts, contract⟩, State.sanko_step_hasLiberties Board.empty_hasLiberties step⟩)

theorem score25_of_opening_family {d : Description 5 5} {hash : Board 5 5 → Nat}
    (family : d.Family hash 49) (checked : checkOpening d hash (2, 2) = true) :
    SankoScoreBracket (State.initial : State 5 5) 25 :=
  ⟨⟨_, lower_after_opening (q := (2, 3)) (by decide) family checked⟩,
    five_five_white_upper⟩

#print axioms checkOpening_correct
#print axioms lower_after_opening
#print axioms score25_of_opening_family
end GoFormal.SankoInitialRoot
