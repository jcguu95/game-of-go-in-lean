import GoFormal.SankoInitialRoot

/-! A conditional entry point for the zero-komi 5×5 Sanko game.

The existence premise below is explicit. This module proves the implication
from a verified strategy tree, not the existence of the external dataset's tree.
-/
namespace GoFormal.FiveByFive
open SankoCheckedFrameRows

/-- A finite strategy table, sound leaf cuts, accepted rows and a valid opening.
Backward row references enforce a terminating strategy DAG; White rows cover
every legal response through `checkRow` and its soundness theorem. -/
structure VerifiedStrategyTree where
  table : Table 5 5
  hash : Board 5 5 → Nat
  cutCheck : CutChecker 5 5
  count : Nat
  root : Nat
  rootRow : Row 5 5
  leaves_sound : ∀ key description, cutCheck key description = true →
    description.Family hash 49
  rows_accepted : CheckedChunks.PrefixAccepted (checkRow table hash cutCheck 49) count
  root_bound : root < count
  root_lookup : table root = some rootRow
  opening_checked : SankoInitialRoot.checkOpening rootRow.description hash (2, 2) = true

/-- The technical existence premise that concrete root verification must supply. -/
def VerifiedStrategyExists : Prop := Nonempty VerifiedStrategyTree

/-- Checked root rows and sound leaves give a strategy after Black's opening. -/
theorem strategy_after_opening_of_verified_tree (tree : VerifiedStrategyTree) :
    tree.rootRow.description.Family tree.hash 49 :=
  family_of_prefix tree.leaves_sound tree.rows_accepted tree.root_bound tree.root_lookup

/-- Attach the legal central opening to an already established continuation. -/
theorem attach_central_opening (tree : VerifiedStrategyTree)
    (continuation : tree.rootRow.description.Family tree.hash 49) :
    Nonempty ((Rules.sanko.playoutSpec rfl 5 5).Certificate .black
      (Outcome.ThresholdWin .black 49) (State.initial : State 5 5)
      (State.initial : State 5 5).terminationRank) := by
  exact SankoInitialRoot.lower_after_opening (q := (2, 3)) (by decide)
    continuation tree.opening_checked

/-- Play the legal central opening, then follow the verified continuation. -/
theorem initial_black_strategy_of_verified_tree (tree : VerifiedStrategyTree) :
    Nonempty ((Rules.sanko.playoutSpec rfl 5 5).Certificate .black
      (Outcome.ThresholdWin .black 49) (State.initial : State 5 5)
      (State.initial : State 5 5).terminationRank) :=
  attach_central_opening tree (strategy_after_opening_of_verified_tree tree)

/-- A verified strategy supplies Black's 25-point lower bound. -/
theorem black_lower_of_verified_strategy (strategy : VerifiedStrategyExists) :
    Nonempty ((Rules.sanko.playoutSpec rfl 5 5).Certificate .black
      (Outcome.ThresholdWin .black 49) (State.initial : State 5 5)
      (State.initial : State 5 5).terminationRank) := by
  obtain ⟨tree⟩ := strategy
  exact initial_black_strategy_of_verified_tree tree

/-- The independent White strategy bounds Black's optimal score from above. -/
theorem white_upper :
    ∃ rank, Nonempty ((Rules.sanko.playoutSpec rfl 5 5).Certificate .white
      (Outcome.ThresholdWin .white 51) (State.initial : State 5 5) rank) :=
  five_five_white_upper

/-- If the technical strategy-existence premise holds, the optimal-play value
is exactly 25 points. The premise is not discharged by this module. -/
theorem value25_of_verified_strategy (strategy : VerifiedStrategyExists) :
    SankoScoreBracket (State.initial : State 5 5) 25 :=
  ⟨⟨_, black_lower_of_verified_strategy strategy⟩, white_upper⟩

#print axioms black_lower_of_verified_strategy
#print axioms strategy_after_opening_of_verified_tree
#print axioms initial_black_strategy_of_verified_tree
#print axioms attach_central_opening
#print axioms white_upper
#print axioms value25_of_verified_strategy
end GoFormal.FiveByFive
