import GoFormal.RootHistory
import GoFormal.GuardedStrategyJoin
import GoFormal.RegionLeaf

/-! Root proof sharing by exact board, turn and pass count. A frame is not a
complete game state: every proof also receives a contract on the actual history.
Captures use the original Sanko transition and no native move label is trusted. -/
namespace GoFormal.SankoFrame
variable {rows cols : Nat} {komi2 : Int}

structure Frame (rows cols : Nat) where
  board : Board rows cols
  toMove : Color
  passes : Nat

theorem Frame.eq_of_fields {f g : Frame rows cols} (board : f.board = g.board)
    (turn : f.toMove = g.toMove) (passes : f.passes = g.passes) : f = g := by
  cases f
  cases g
  cases board
  cases turn
  cases passes
  rfl

structure Frame.Matches (f : Frame rows cols) (s : State rows cols) : Prop where
  board : s.board = f.board
  toMove : s.toMove = f.toMove
  passes : s.consecutivePasses = f.passes
  playing : s.phase = .playing

def Frame.Guard (f : Frame rows cols) (required : List (Board rows cols))
    (allowed : Board rows cols → Prop) (s : State rows cols) : Prop :=
  f.Matches s ∧ s.HistoryContract required allowed

abbrev Family (komi2 : Int) (f : Frame rows cols) (required : List (Board rows cols))
    (allowed : Board rows cols → Prop) : Prop :=
  GameSpec.GuardedStrategyJoin.Family (Rules.sanko.playoutSpec rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) State.terminationRank (f.Guard required allowed)

abbrev Child (komi2 : Int) (rows cols : Nat) :=
  GameSpec.GuardedStrategyJoin.Child (Rules.sanko.playoutSpec rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) State.terminationRank

abbrev Covered (komi2 : Int) (children : List (Child komi2 rows cols)) (s : State rows cols) :=
  GameSpec.GuardedStrategyJoin.Covered (Rules.sanko.playoutSpec rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) State.terminationRank children s

def TerminalGood (komi2 : Int) (s : State rows cols) : Prop :=
  ∃ outcome, s.phase = .finished outcome ∧ Outcome.ThresholdWin .black komi2 outcome

theorem terminal_family : GameSpec.GuardedStrategyJoin.Family
    (Rules.sanko.playoutSpec rfl rows cols) .black (Outcome.ThresholdWin .black komi2)
    State.terminationRank (TerminalGood komi2 (rows := rows) (cols := cols)) := by
  intro s valid
  obtain ⟨outcome, phase, good⟩ := valid
  refine ⟨.stop ⟨outcome, phase⟩ ⟨outcome, phase⟩ ?_⟩
  intro other result
  have same : other = outcome := Phase.finished.inj (result.symm.trans phase)
  simpa [same] using good

def terminalChild : Child komi2 rows cols := ⟨TerminalGood komi2, terminal_family⟩

def Frame.afterStone (f : Frame rows cols) (p : Point rows cols) : Board rows cols :=
  f.board.placeAndCapture f.toMove p

def Frame.StonePossible (f : Frame rows cols) (p : Point rows cols) : Prop :=
  f.board p = none ∧ ((f.afterStone p).liberties ((f.afterStone p).component p)).Nonempty

instance (f : Frame rows cols) (p : Point rows cols) : Decidable (f.StonePossible p) := by
  unfold Frame.StonePossible
  infer_instance

def Frame.afterStoneFrame (f : Frame rows cols) (p : Point rows cols) : Frame rows cols :=
  ⟨f.afterStone p, f.toMove.other, 0⟩

def Frame.afterPassFrame (f : Frame rows cols) : Frame rows cols :=
  ⟨f.board, f.toMove.other, f.passes + 1⟩

theorem stone_possible_of_step {f : Frame rows cols} {s t : State rows cols}
    {p : Point rows cols} (frameFacts : f.Matches s)
    (step : s.play? Rules.sanko (.place p) = some t) : f.StonePossible p := by
  have facts := State.sanko_stone_facts step
  refine ⟨by simpa [frameFacts.board] using facts.empty, ?_⟩
  have board : t.board = f.afterStone p := by
    simpa [Frame.afterStone, frameFacts.board, frameFacts.toMove] using facts.board
  simpa [board] using facts.liberty

theorem stone_target_matches {f : Frame rows cols} {s t : State rows cols}
    {p : Point rows cols} (frameFacts : f.Matches s)
    (step : s.play? Rules.sanko (.place p) = some t) : (f.afterStoneFrame p).Matches t := by
  have facts := State.sanko_stone_facts step
  exact ⟨by simpa [Frame.afterStoneFrame, Frame.afterStone, frameFacts.board, frameFacts.toMove]
      using facts.board,
    by simpa [Frame.afterStoneFrame, frameFacts.toMove] using facts.toMove,
    facts.passes, facts.phase⟩

theorem stone_enabled {f : Frame rows cols} {s : State rows cols}
    {p : Point rows cols} {allowed : Board rows cols → Prop}
    (frameFacts : f.Matches s) (possible : f.StonePossible p)
    (allows : s.HistoryAllows allowed) (fresh : ¬allowed (f.afterStone p)) :
    s.Legal Rules.sanko (.place p) := by
  have empty : s.board p = none := by simpa [frameFacts.board] using possible.1
  have liberty : ((s.board.placeAndCapture s.toMove p).liberties
      ((s.board.placeAndCapture s.toMove p).component p)).Nonempty := by
    simpa [Frame.afterStone, frameFacts.board, frameFacts.toMove] using possible.2
  have stone := State.stone_result_sanko_of_liberty empty liberty
  have excluded : ¬allowed (s.board.placeAndCapture s.toMove p) := by
    simpa [Frame.afterStone, frameFacts.board, frameFacts.toMove] using fresh
  exact ⟨_, State.legal_place_of_history_allows frameFacts.playing allows stone excluded⟩

/-- An omitted opponent placement must have an exact repeated target board
in the positive guard. A producer's PSK flag alone proves nothing. -/
theorem stone_forbidden_of_seen {f : Frame rows cols} {s : State rows cols}
    {required : List (Board rows cols)} {p : Point rows cols}
    (frameFacts : f.Matches s) (seen : s.BoardsSeen required)
    (old : f.afterStone p ∈ required) : ¬s.Legal Rules.sanko (.place p) := by
  rintro ⟨t, step⟩
  have facts := State.stone_step_facts step
  obtain ⟨board, prisoners, target, fresh⟩ := facts.2
  have targetBoard : t.board = f.afterStone p := (stone_target_matches frameFacts step).board
  have same : board = f.afterStone p := by
    rw [target] at targetBoard
    exact targetBoard
  obtain ⟨past, member, equal⟩ := seen _ old
  exact ((State.mem_unseenBoards s board).mp fresh) ⟨past, member, equal.trans same.symm⟩

theorem pass_target_matches {f : Frame rows cols} {s t : State rows cols}
    (frameFacts : f.Matches s) (notFinished : f.passes + 1 < 2)
    (step : s.play? Rules.sanko .pass = some t) : f.afterPassFrame.Matches t := by
  have facts := State.sanko_pass_facts frameFacts.playing step
  refine ⟨facts.board.trans frameFacts.board,
    by simpa [Frame.afterPassFrame, frameFacts.toMove] using facts.toMove,
    by simpa [Frame.afterPassFrame, frameFacts.passes] using facts.passes, ?_⟩
  rw [facts.phase]
  simp [frameFacts.passes, Nat.not_le.mpr notFinished]

/-- A source contract transfers to a child's exact frame. The child may
require its newly recorded board or an older board explicitly guarded here. -/
theorem stone_child_guard {f : Frame rows cols} {s t : State rows cols}
    {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop} {p : Point rows cols}
    (guard : f.Guard required allowed s)
    (step : s.play? Rules.sanko (.place p) = some t)
    (coverage : ∀ board ∈ childRequired,
      board ∈ required ∨ board = f.board ∨ board = f.afterStone p)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed (f.afterStone p)) :
    (f.afterStoneFrame p).Guard childRequired childAllowed t := by
  have target := stone_target_matches guard.1 step
  refine ⟨target, State.history_contract_sanko_step guard.1.playing guard.2 step ?_
    extension ?_⟩
  · intro board member
    simpa [guard.1.board, target.board, Frame.afterStoneFrame] using coverage board member
  · simpa [target.board, Frame.afterStoneFrame] using newAllowed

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
  let next : GameSpec.GuardedStrategyJoin.Child (Rules.sanko.playoutSpec rfl rows cols)
      .black (Outcome.ThresholdWin .black komi2) State.terminationRank :=
    ⟨(f.afterStoneFrame p).Guard childRequired childAllowed, child⟩
  apply GameSpec.GuardedStrategyJoin.choose
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt (Move.place p) [next]
  · intro s guard
    change Controller.player s.toMove = Controller.player .black
    rw [guard.1.toMove, black]
  · intro s guard
    exact stone_enabled guard.1 possible guard.2.allows fresh
  · intro s guard t step
    exact ⟨next, List.mem_cons_self,
      stone_child_guard guard step coverage extension newAllowed⟩

theorem pass_child_guard {f : Frame rows cols} {s t : State rows cols}
    {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop}
    (guard : f.Guard required allowed s) (notFinished : f.passes + 1 < 2)
    (step : s.play? Rules.sanko .pass = some t)
    (coverage : ∀ board ∈ childRequired, board ∈ required ∨ board = f.board)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed f.board) :
    f.afterPassFrame.Guard childRequired childAllowed t := by
  have target := pass_target_matches guard.1 notFinished step
  refine ⟨target, State.history_contract_sanko_step guard.1.playing guard.2 step ?_
    extension ?_⟩
  · intro board member
    rcases coverage board member with old | current
    · exact Or.inl old
    · exact Or.inr (Or.inl (current.trans guard.1.board.symm))
  · simpa [target.board, Frame.afterPassFrame] using newAllowed

/-- A Black pass can continue the game. Passes do not need positional-superko
freshness, but the actual child's history contract must still be established. -/
theorem choose_pass {f : Frame rows cols} {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop}
    (black : f.toMove = .black) (notFinished : f.passes + 1 < 2)
    (coverage : ∀ board ∈ childRequired, board ∈ required ∨ board = f.board)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed f.board)
    (child : Family komi2 f.afterPassFrame childRequired childAllowed) :
    Family komi2 f required allowed := by
  let next : Child komi2 rows cols := ⟨f.afterPassFrame.Guard childRequired childAllowed, child⟩
  apply GameSpec.GuardedStrategyJoin.choose
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt (Move.pass) [next]
  · intro s guard
    change Controller.player s.toMove = Controller.player .black
    rw [guard.1.toMove, black]
  · intro s guard
    exact ⟨s.advance Rules.sanko s.board s.prisoners true,
      by simp [State.play?, guard.1.playing, Rules.sanko]⟩
  · intro s guard t step
    exact ⟨next, List.mem_cons_self,
      pass_child_guard guard notFinished step coverage extension newAllowed⟩

#print axioms choose_pass

theorem resign_white_terminal {f : Frame rows cols} {s t : State rows cols}
    (frameFacts : f.Matches s) (white : f.toMove = .white)
    (step : s.play? Rules.sanko .resign = some t) : TerminalGood komi2 t := by
  refine ⟨.resigned .white, ?_, by simp [Outcome.ThresholdWin, Color.other]⟩
  rw [State.sanko_resign_target frameFacts.playing step]
  simp [frameFacts.toMove, white]

theorem pass_finished_terminal {f : Frame rows cols} {s t : State rows cols}
    (frameFacts : f.Matches s) (onePass : f.passes = 1)
    (score : komi2 < margin2 Rules.sanko f.board {})
    (step : s.play? Rules.sanko .pass = some t) : TerminalGood komi2 t := by
  have passes : s.consecutivePasses = 1 := frameFacts.passes.trans onePass
  have phase := State.pass_one_scores_current_board frameFacts.playing passes step
  have sameMargin : margin2 Rules.sanko s.board s.prisoners =
      margin2 Rules.sanko f.board {} := by
    rw [frameFacts.board]
    rfl
  refine ⟨.scored (margin2 Rules.sanko f.board {}), ?_, ?_⟩
  · simpa [sameMargin] using phase
  · exact score

theorem choose_finishing_pass {f : Frame rows cols} {required : List (Board rows cols)}
    {allowed : Board rows cols → Prop} (black : f.toMove = .black)
    (onePass : f.passes = 1) (score : komi2 < margin2 Rules.sanko f.board {}) :
    Family komi2 f required allowed := by
  apply GameSpec.GuardedStrategyJoin.choose
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt
    (Move.pass : Move rows cols) [terminalChild]
  · intro s guard
    change Controller.player s.toMove = Controller.player .black
    rw [guard.1.toMove, black]
  · intro s guard
    exact ⟨s.advance Rules.sanko s.board s.prisoners true,
      by simp [State.play?, guard.1.playing, Rules.sanko]⟩
  · intro s guard t step
    exact ⟨terminalChild, List.mem_cons_self,
      pass_finished_terminal guard.1 onePass score step⟩

/-- The data must prove coverage for the actual pass and for every actual
legal point placement. Resignation is covered by the genuine terminal goal.
No enumeration of only the producer's legal moves is used here. -/
theorem respond_white {f : Frame rows cols} {required : List (Board rows cols)}
    {allowed : Board rows cols → Prop} (white : f.toMove = .white)
    (children : List (Child komi2 rows cols)) (resignation : terminalChild ∈ children)
    (passCovered : ∀ s, f.Guard required allowed s → ∀ t,
      s.play? Rules.sanko .pass = some t → Covered komi2 children t)
    (placeCovered : ∀ p s, f.Guard required allowed s → ∀ t,
      s.play? Rules.sanko (.place p) = some t → Covered komi2 children t) :
    Family komi2 f required allowed := by
  apply GameSpec.GuardedStrategyJoin.respond
    (g := Rules.sanko.playoutSpec rfl rows cols) State.sanko_step_rank_lt children
  · intro s guard
    change Controller.player s.toMove ≠ Controller.player .black
    rw [guard.1.toMove, white]
    decide
  · intro s guard
    exact ⟨Move.pass, s.advance Rules.sanko s.board s.prisoners true,
      by simp [State.play?, guard.1.playing, Rules.sanko]⟩
  · intro s guard move t step
    cases move with
    | place p => exact placeCovered p s guard t step
    | pass => exact passCovered s guard t step
    | resign => exact ⟨terminalChild, resignation, resign_white_terminal guard.1 white step⟩

end GoFormal.SankoFrame

namespace GoFormal.PureEyeLeaf
variable {rows cols : Nat}

theorem conditions_same_frame {g : PureEyeFamily.Geometry rows cols}
    {owner : Color} {komi2 : Int} {s t : State rows cols}
    (before : Conditions g owner komi2 s) (board : t.board = s.board)
    (turn : t.toMove = s.toMove) (passes : t.consecutivePasses = s.consecutivePasses)
    (playing : t.phase = .playing) (protection : t.territoryProtected owner g.territory) :
    Conditions g owner komi2 t := by
  obtain ⟨_, oldPasses, continues, enough, holds, valid, _⟩ := before
  exact ⟨playing, by simpa [passes] using oldPasses,
    by simpa [State.staticContinuesFor, passes, turn] using continues,
    enough, by simpa [board] using holds, by simpa [board] using valid, protection⟩

end GoFormal.PureEyeLeaf

namespace GoFormal.RegionLeaf
variable {rows cols : Nat}

theorem conditions_same_frame {w : Witness rows cols} {g : PureEyeFamily.Geometry rows cols}
    {komi2 : Int} {s t : State rows cols} (before : Conditions w g komi2 s)
    (board : t.board = s.board) (turn : t.toMove = s.toMove)
    (passes : t.consecutivePasses = s.consecutivePasses) (playing : t.phase = .playing)
    (protection : t.territoryProtected .black
      (RegionWorld.territory g w.configs Finset.univ)) : Conditions w g komi2 t := by
  obtain ⟨_, valid, holds, related, enclosure, separate, disjoint, _, oldPasses,
    continues, enough, white⟩ := before
  exact ⟨playing, by simpa [board] using valid, by simpa [board] using holds,
    by simpa [board] using related, by simpa [board] using enclosure, separate, disjoint,
    protection, by simpa [passes] using oldPasses,
    by simpa [State.staticContinuesFor, passes, turn] using continues, enough, white⟩

/-- A verified static witness becomes a family over every actual history
satisfying its explicit protection predicate. The template is checked once. -/
theorem frame_family (w : Witness rows cols) (valid : w.pure.Valid)
    (localStrategies : w.LocalStrategies) (f : SankoFrame.Frame rows cols)
    (template : State rows cols) (frameFacts : f.Matches template)
    (conditions : Conditions w (w.pure.geometry valid) 49 template)
    (required : List (Board rows cols)) (allowed : Board rows cols → Prop)
    (protects : ∀ board, allowed board → ∀ p ∈
      RegionWorld.territory (w.pure.geometry valid) w.configs Finset.univ,
      board p = some .black → f.board p = some .black) :
    SankoFrame.Family 49 f required allowed := by
  intro s guard
  have sameBoard : s.board = template.board := guard.1.board.trans frameFacts.board.symm
  have sameTurn : s.toMove = template.toMove := guard.1.toMove.trans frameFacts.toMove.symm
  have samePasses : s.consecutivePasses = template.consecutivePasses :=
    guard.1.passes.trans frameFacts.passes.symm
  have protection := State.territory_protected_of_history_allows guard.2.allows
    (fun board permitted p inside occupied => by
      rw [guard.1.board]
      exact protects board permitted p inside occupied)
  exact conditions_sound w 49 s valid
    (conditions_same_frame conditions sameBoard sameTurn samePasses guard.1.playing protection)
    localStrategies

#print axioms frame_family
#print axioms conditions_same_frame
end GoFormal.RegionLeaf

#print axioms GoFormal.SankoFrame.choose_stone
#print axioms GoFormal.SankoFrame.stone_forbidden_of_seen
#print axioms GoFormal.SankoFrame.choose_finishing_pass
#print axioms GoFormal.SankoFrame.respond_white
