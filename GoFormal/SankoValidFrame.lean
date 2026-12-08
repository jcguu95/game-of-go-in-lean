import GoFormal.HistoryFilterExceptions
import GoFormal.BoardValidity

/-! Shared strategies that carry the already proved legal-play board invariant.
This removes repeated full-board liberty calculations at static leaves.
Empty-board validity and its preservation are proved in BoardValidity. -/
namespace GoFormal.SankoValidFrame
open SankoFrame
variable {rows cols : Nat} {komi2 : Int}

def Guard (f : Frame rows cols) (required : List (Board rows cols))
    (allowed : Board rows cols → Prop) (s : State rows cols) : Prop :=
  f.Guard required allowed s ∧ s.board.HasLiberties

abbrev Family (komi2 : Int) (f : Frame rows cols) (required : List (Board rows cols))
    (allowed : Board rows cols → Prop) : Prop :=
  GameSpec.GuardedStrategyJoin.Family (Rules.sanko.playoutSpec rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) State.terminationRank (Guard f required allowed)

theorem stone_child_guard {f : Frame rows cols} {s t : State rows cols}
    {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop} {p : Point rows cols}
    (guard : Guard f required allowed s) (step : s.play? Rules.sanko (.place p) = some t)
    (coverage : ∀ board ∈ childRequired,
      board ∈ required ∨ board = f.board ∨ board = f.afterStone p)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed (f.afterStone p)) :
    Guard (f.afterStoneFrame p) childRequired childAllowed t :=
  ⟨SankoFrame.stone_child_guard guard.1 step coverage extension newAllowed,
    State.sanko_step_hasLiberties guard.2 step⟩

theorem pass_child_guard {f : Frame rows cols} {s t : State rows cols}
    {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop}
    (guard : Guard f required allowed s) (notFinished : f.passes + 1 < 2)
    (step : s.play? Rules.sanko .pass = some t)
    (coverage : ∀ board ∈ childRequired, board ∈ required ∨ board = f.board)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed f.board) :
    Guard f.afterPassFrame childRequired childAllowed t :=
  ⟨SankoFrame.pass_child_guard guard.1 notFinished step coverage extension newAllowed,
    State.sanko_step_hasLiberties guard.2 step⟩

theorem choose_stone {f : Frame rows cols} {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop} {p : Point rows cols}
    (black : f.toMove = .black) (possible : f.StonePossible p)
    (fresh : ¬allowed (f.afterStone p))
    (coverage : ∀ board ∈ childRequired,
      board ∈ required ∨ board = f.board ∨ board = f.afterStone p)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed (f.afterStone p))
    (child : Family komi2 (f.afterStoneFrame p) childRequired childAllowed) :
    Family komi2 f required allowed := by
  let next : Child komi2 rows cols := ⟨Guard (f.afterStoneFrame p) childRequired childAllowed, child⟩
  apply GameSpec.GuardedStrategyJoin.choose
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt (Move.place p) [next]
  · intro s guard
    change Controller.player s.toMove = Controller.player .black
    rw [guard.1.1.toMove, black]
  · intro s guard
    exact SankoFrame.stone_enabled guard.1.1 possible guard.1.2.allows fresh
  · intro s guard t step
    exact ⟨next, List.mem_cons_self, stone_child_guard guard step coverage extension newAllowed⟩

theorem choose_pass {f : Frame rows cols} {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop}
    (black : f.toMove = .black) (notFinished : f.passes + 1 < 2)
    (coverage : ∀ board ∈ childRequired, board ∈ required ∨ board = f.board)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed f.board)
    (child : Family komi2 f.afterPassFrame childRequired childAllowed) :
    Family komi2 f required allowed := by
  let next : Child komi2 rows cols := ⟨Guard f.afterPassFrame childRequired childAllowed, child⟩
  apply GameSpec.GuardedStrategyJoin.choose
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt (Move.pass) [next]
  · intro s guard
    change Controller.player s.toMove = Controller.player .black
    rw [guard.1.1.toMove, black]
  · intro s guard
    exact ⟨s.advance Rules.sanko s.board s.prisoners true,
      by simp [State.play?, guard.1.1.playing, Rules.sanko]⟩
  · intro s guard t step
    exact ⟨next, List.mem_cons_self,
      pass_child_guard guard notFinished step coverage extension newAllowed⟩

theorem choose_finishing_pass {f : Frame rows cols} {required : List (Board rows cols)}
    {allowed : Board rows cols → Prop} (black : f.toMove = .black)
    (onePass : f.passes = 1) (score : komi2 < margin2 Rules.sanko f.board {}) :
    Family komi2 f required allowed :=
  fun s guard => SankoFrame.choose_finishing_pass black onePass score s guard.1

theorem respond_white {f : Frame rows cols} {required : List (Board rows cols)}
    {allowed : Board rows cols → Prop} (white : f.toMove = .white)
    (children : List (Child komi2 rows cols)) (resignation : terminalChild ∈ children)
    (passCovered : ∀ s, Guard f required allowed s → ∀ t,
      s.play? Rules.sanko .pass = some t → Covered komi2 children t)
    (placeCovered : ∀ p s, Guard f required allowed s → ∀ t,
      s.play? Rules.sanko (.place p) = some t → Covered komi2 children t) :
    Family komi2 f required allowed := by
  apply GameSpec.GuardedStrategyJoin.respond
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt children
  · intro s guard
    change Controller.player s.toMove ≠ Controller.player .black
    rw [guard.1.1.toMove, white]
    decide
  · intro s guard
    exact ⟨Move.pass, s.advance Rules.sanko s.board s.prisoners true,
      by simp [State.play?, guard.1.1.playing, Rules.sanko]⟩
  · intro s guard move t step
    cases move with
    | place p => exact placeCovered p s guard t step
    | pass => exact passCovered s guard t step
    | resign => exact ⟨terminalChild, resignation,
        SankoFrame.resign_white_terminal guard.1.1 white step⟩

theorem pure_family (w : PureEyeLeaf.Witness rows cols) (valid : w.Valid)
    (komi2 : Int) (f : Frame rows cols) (template : State rows cols)
    (frameFacts : f.Matches template)
    (conditions : template.board.HasLiberties →
      PureEyeLeaf.Conditions (w.geometry valid) .black komi2 template)
    (required : List (Board rows cols)) (allowed : Board rows cols → Prop)
    (protects : ∀ past, allowed past → ∀ p ∈ (w.geometry valid).territory,
      past p = some .black → f.board p = some .black) :
    Family komi2 f required allowed := by
  intro s guard
  have sameBoard := guard.1.1.board.trans frameFacts.board.symm
  have sameTurn := guard.1.1.toMove.trans frameFacts.toMove.symm
  have samePasses := guard.1.1.passes.trans frameFacts.passes.symm
  have templateValid : template.board.HasLiberties := by simpa only [sameBoard] using guard.2
  have protection := State.territory_protected_of_history_allows guard.1.2.allows
    (fun past permitted p inside occupied => by
      rw [guard.1.1.board]
      exact protects past permitted p inside occupied)
  have actual := PureEyeLeaf.conditions_same_frame (conditions templateValid)
    sameBoard sameTurn samePasses guard.1.1.playing protection
  exact PureEyeLeaf.check_sound w .black komi2 s (by simp [PureEyeLeaf.check, valid, actual])

theorem region_family (w : RegionLeaf.Witness rows cols) (valid : w.pure.Valid)
    (locals : w.LocalStrategies) (komi2 : Int) (f : Frame rows cols) (template : State rows cols)
    (frameFacts : f.Matches template)
    (conditions : template.board.HasLiberties →
      RegionLeaf.Conditions w (w.pure.geometry valid) komi2 template)
    (required : List (Board rows cols)) (allowed : Board rows cols → Prop)
    (protects : ∀ past, allowed past → ∀ p ∈ RegionWorld.territory (w.pure.geometry valid)
      w.configs Finset.univ, past p = some .black → f.board p = some .black) :
    Family komi2 f required allowed := by
  intro s guard
  have sameBoard := guard.1.1.board.trans frameFacts.board.symm
  have sameTurn := guard.1.1.toMove.trans frameFacts.toMove.symm
  have samePasses := guard.1.1.passes.trans frameFacts.passes.symm
  have templateValid : template.board.HasLiberties := by simpa only [sameBoard] using guard.2
  have protection := State.territory_protected_of_history_allows guard.1.2.allows
    (fun past permitted p inside occupied => by
      rw [guard.1.1.board]
      exact protects past permitted p inside occupied)
  have actual := RegionLeaf.conditions_same_frame (conditions templateValid)
    sameBoard sameTurn samePasses guard.1.1.playing protection
  exact RegionLeaf.conditions_sound w komi2 s valid actual locals

#print axioms choose_stone
#print axioms choose_pass
#print axioms pure_family
#print axioms region_family
end GoFormal.SankoValidFrame
