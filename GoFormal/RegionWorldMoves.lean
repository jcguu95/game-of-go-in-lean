import GoFormal.RegionWorld

/-! Actual interleaving transitions preserve the finite-region world.
Local certificate continuation is derived from its constructors. -/
namespace GoFormal.RegionWorldMoves
open PureEyeFamily LocalRegion RegionCorrespondence RegionWhiteBridge RegionBlackBridge
open RegionOutside RegionWorld
variable {rows cols count : Nat}

theorem local_step_turn {c : Config rows cols} {s t : Position rows cols}
    {m : Action rows cols} (step : c.play? s m = some t) : t.toMove = s.toMove.other := by
  by_cases stopped : c.stopped s = true
  · simp [Config.play?, stopped] at step
  by_cases valid : c.valid s
  · simp only [Config.play?, stopped, valid, not_true_eq_false, ite_false] at step
    cases turn : s.toMove <;> cases m <;> simp only [turn] at step
    all_goals split_ifs at step <;> simp_all
    all_goals subst t; rfl
  · simp [Config.play?, valid] at step

theorem local_step_vacant {c : Config rows cols} {s t : Position rows cols}
    {played : Point rows cols} (step : c.play? s (.place played) = some t) :
    played ∈ c.empty s := by
  by_contra absent
  by_cases stopped : c.stopped s = true
  · simp [Config.play?, stopped] at step
  by_cases valid : c.valid s
  · cases turn : s.toMove <;> simp [Config.play?, stopped, valid, turn, absent] at step
  · simp [Config.play?, valid] at step

private theorem opponent_continuation {game : GameSpec} {owner : Color}
    {goal : game.Result → Prop} {s t : game.State} {n : Nat} {m : game.Action}
    (certificate : game.Certificate owner goal s n)
    (opponent : game.controller s ≠ .player owner) (step : game.Step s m t) :
    ∃ k, Nonempty (game.Certificate owner goal t k) := by
  cases certificate with
  | stop terminal _ _ => exact False.elim (game.terminal_no_step terminal step)
  | choose controller _ _ _ => exact False.elim (opponent controller)
  | respond _ _ next => exact ⟨_, ⟨next m t step⟩⟩

private theorem owner_selection {game : GameSpec} {owner : Color}
    {goal : game.Result → Prop} {s : game.State} {n : Nat}
    (certificate : game.Certificate owner goal s n)
    (own : game.controller s = .player owner) (running : ¬game.Terminal s) :
    ∃ m t, game.Step s m t ∧ ∃ k, Nonempty (game.Certificate owner goal t k) := by
  cases certificate with
  | stop terminal _ _ => exact False.elim (running terminal)
  | choose _ action enabled next =>
      obtain ⟨t, step⟩ := enabled
      exact ⟨action, t, step, _, ⟨next t step⟩⟩
  | respond controller _ _ => exact False.elim (controller own)

theorem white_child {c : Config rows cols} (pack : Pack c)
    (white : pack.position.toMove = .white) {next : Position rows cols} {m : Action rows cols}
    (step : c.play? pack.position m = some next) :
    ∃ child : Pack c, child.position = next := by
  obtain ⟨budget, ⟨certificate⟩⟩ := opponent_continuation pack.certificate
    (by simp [white]) step
  exact ⟨⟨next, budget, certificate⟩, rfl⟩

theorem black_selection {c : Config rows cols} (pack : Pack c)
    (black : pack.position.toMove = .black) (running : c.stopped pack.position = false) :
    ∃ (played : Point rows cols) (child : Pack c),
      c.play? pack.position (.place played) = some child.position ∧
      child.position.toMove = .white := by
  obtain ⟨action, next, step, budget, ⟨certificate⟩⟩ := owner_selection pack.certificate
    (by simp [black]) (by simp [running])
  cases action with
  | pass => simp [Config.play?, black] at step
  | place played =>
      exact ⟨played, ⟨next, budget, certificate⟩, step,
        by simpa [black, Color.other] using local_step_turn step⟩

theorem enclosure_after {g : Geometry rows cols} {c : Config rows cols}
    {b b' : Board rows cols} (enclosure : Enclosure g c b) (holds : Holds g .black b') :
    Enclosure g c b' := ⟨holds, enclosure.boundary, enclosure.anchors, enclosure.complete⟩

/-- A selected Black fill updates only its exact local pack. Every other
region remains related to the actual captured board. -/
theorem black_reply_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s : State rows cols} (world : World g configs active packs komi2 s)
    {i : Fin count} (chosen : i ∈ active) (child : Pack (configs i))
    (running : (configs i).stopped (packs i).position = false)
    (black : (packs i).position.toMove = .black) (globalBlack : s.toMove = .black)
    {played : Point rows cols}
    (localStep : (configs i).play? (packs i).position (.place played) = some child.position) :
    ∃ t, s.play? Rules.sanko (.place played) = some t ∧
      World g configs active (replace configs packs i child) komi2 t := by
  have vacant := local_step_vacant localStep
  have inside := (Finset.mem_sdiff.mp vacant).1
  have empty := (empty_iff (world.related i chosen) inside).mpr vacant
  obtain ⟨t, actual, nextRelated, nextHolds, _, passes, _⟩ := global_black_reply
    (world.related i chosen) (world.enclosure i chosen) (world.separate i chosen) running
    black globalBlack world.playing (protection_region world chosen) localStep
  have facts := State.sanko_stone_facts actual
  have board : t.board = s.board.placeAndCapture .black played := by rw [facts.board, globalBlack]
  refine ⟨t, actual, facts.phase, State.sanko_step_hasLiberties world.valid actual, nextHolds,
    ?_, ?_, world.separate, world.disjoint, ?_, ?_, ?_, world.enough⟩
  · intro j activeJ
    by_cases same : j = i
    · subst j
      simpa using nextRelated
    · rw [replace_other configs packs i j child same, board]
      apply black_outside_related (world.related j activeJ) empty
      intro member
      exact Finset.disjoint_left.mp (world.disjoint i chosen j activeJ (fun equal => same equal.symm))
        inside member
  · intro j activeJ
    exact enclosure_after (world.enclosure j activeJ) nextHolds
  · apply State.sanko_step_territory_protected world.playing world.protection actual
    intro p _ occupied
    rw [board]
    exact Board.placeAndCapture_retains_own empty occupied
  · omega
  · rintro ⟨one, _⟩
    omega

theorem white_after_black {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {i : Fin count}
    (others : ∀ j ∈ active, j ≠ i → (packs j).position.toMove = .white)
    (child : Pack (configs i)) (white : child.position.toMove = .white) :
    WhiteTurn configs active (replace configs packs i child) := by
  intro j member
  by_cases same : j = i
  · subst j
    simpa using white
  · rw [replace_other configs packs i j child same]
    exact others j member same

/-- An actual White stone preserves all old room reserves and every Black
stone in the protected history union, provided its selected-region fills survive. -/
theorem white_stone_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs nextPacks : ∀ i, Pack (configs i)} {komi2 : Int}
    {s t : State rows cols} {played : Point rows cols}
    (world : World g configs active packs komi2 s) (globalWhite : s.toMove = .white)
    (step : s.play? Rules.sanko (.place played) = some t)
    (related : ∀ i ∈ active, Related (configs i) (nextPacks i).position t.board)
    (retained : ∀ p ∈ footprints configs active, s.board p = some .black → t.board p = some .black) :
    World g configs active nextPacks komi2 t := by
  have facts := State.sanko_stone_facts step
  have board : t.board = s.board.placeAndCapture .white played := by rw [facts.board, globalWhite]
  have nextHolds : Holds g .black t.board := by
    have liberty := facts.liberty
    rw [board] at liberty ⊢
    exact holds_after_opponent_capture world.holds facts.empty liberty
  refine ⟨facts.phase, State.sanko_step_hasLiberties world.valid step, nextHolds, related,
    ?_, world.separate, world.disjoint, ?_, ?_, ?_, world.enough⟩
  · intro i member
    exact enclosure_after (world.enclosure i member) nextHolds
  · apply State.sanko_step_territory_protected world.playing world.protection step
    intro p member occupied
    rcases Finset.mem_union.mp member with room | unfinished
    · rw [board]
      exact protected_survives_opponent_capture world.holds (Finset.mem_union_right _ room)
        occupied facts.empty
    · exact retained p unfinished occupied
  · have passes := facts.passes
    omega
  · rintro ⟨one, _⟩
    have passes := facts.passes
    omega

theorem white_outside_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s t : State rows cols} {played : Point rows cols}
    (world : World g configs active packs komi2 s) (globalWhite : s.toMove = .white)
    (outside : played ∉ footprints configs active)
    (step : s.play? Rules.sanko (.place played) = some t) :
    World g configs active packs komi2 t := by
  have facts := State.sanko_stone_facts step
  have board : t.board = s.board.placeAndCapture .white played := by rw [facts.board, globalWhite]
  apply white_stone_world world globalWhite step
  · intro i member
    rw [board]
    exact white_outside_related (world.related i member) (world.enclosure i member) facts.empty
      (fun inside => outside (footprint_mem member inside))
  · intro p member occupied
    obtain ⟨i, activeI, inside⟩ := Finset.mem_biUnion.mp member
    have fill := ((world.related i activeI).black p inside).mp occupied
    rw [board]
    exact black_fill_survives_white_outside (world.related i activeI) (world.enclosure i activeI)
      facts.empty (fun inside => outside (footprint_mem activeI inside)) fill

/-- The focused region obtains its covered Black-turn child. White's stone
cannot alter another region's masks or destroy historical Black protection. -/
theorem white_inside_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s t : State rows cols} {played : Point rows cols}
    (world : World g configs active packs komi2 s) (white : WhiteTurn configs active packs)
    (globalWhite : s.toMove = .white) {i : Fin count} (chosen : i ∈ active)
    (inside : played ∈ (configs i).region)
    (running : (configs i).stopped (packs i).position = false)
    (step : s.play? Rules.sanko (.place played) = some t) :
    ∃ child : Pack (configs i),
      World g configs active (replace configs packs i child) komi2 t ∧
      child.position.toMove = .black := by
  obtain ⟨next, localStep, nextRelated, survive⟩ := global_white_reply
    (world.related i chosen) (world.enclosure i chosen) (packs i).certificate running
    (white i chosen) globalWhite inside step
  obtain ⟨child, samePosition⟩ := white_child (packs i) (white i chosen) localStep
  have facts := State.sanko_stone_facts step
  have board : t.board = s.board.placeAndCapture .white played := by rw [facts.board, globalWhite]
  refine ⟨child, ?_, ?_⟩
  · apply white_stone_world world globalWhite step
    · intro j activeJ
      by_cases same : j = i
      · subst j
        rw [replace_same, samePosition]
        exact nextRelated
      · rw [replace_other configs packs i j child same, board]
        apply white_outside_related (world.related j activeJ) (world.enclosure j activeJ) facts.empty
        intro member
        exact Finset.disjoint_left.mp (world.disjoint i chosen j activeJ (fun equal => same equal.symm))
          inside member
    · intro p member occupied
      obtain ⟨j, activeJ, inRegion⟩ := Finset.mem_biUnion.mp member
      have fill := ((world.related j activeJ).black p inRegion).mp occupied
      by_cases same : j = i
      · subst j
        exact survive p fill
      · rw [board]
        apply black_fill_survives_white_outside (world.related j activeJ) (world.enclosure j activeJ)
          facts.empty (fun member => Finset.disjoint_left.mp
            (world.disjoint i chosen j activeJ (fun equal => same equal.symm)) inside member) fill
  · rw [samePosition]
    simpa [white i chosen, Color.other] using local_step_turn localStep

theorem white_pass_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s t : State rows cols} (world : World g configs active packs komi2 s)
    (globalWhite : s.toMove = .white) (step : s.play? Rules.sanko .pass = some t) :
    World g configs active packs komi2 t := by
  have opponent : s.toMove ≠ Color.black := by simp [globalWhite]
  have zero : s.consecutivePasses = 0 := by
    have notOne : s.consecutivePasses ≠ 1 := fun one => world.continues ⟨one, opponent⟩
    have bounded := world.passes
    omega
  have facts := State.sanko_pass_facts world.playing step
  have nextBlack : t.toMove = .black := by simpa [globalWhite, Color.other] using facts.toMove
  refine ⟨State.safe_opponent_pass_keeps_playing world.playing world.passes opponent
    world.continues step, ?_, ?_, ?_, ?_, world.separate, world.disjoint, ?_, ?_, ?_, world.enough⟩
  · rw [facts.board]
    exact world.valid
  · rw [facts.board]
    exact world.holds
  · intro i member
    rw [facts.board]
    exact world.related i member
  · intro i member
    rw [facts.board]
    exact world.enclosure i member
  · apply State.sanko_step_territory_protected world.playing world.protection step
    intro p _ occupied
    rw [facts.board]
    exact occupied
  · rw [facts.passes, zero]
  · rintro ⟨_, different⟩
    exact different nextBlack

/-- A global Black turn can consume a local White pass without taking an
actual Go pass. Only the local certificate's controller changes. -/
theorem simulated_white_pass {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s : State rows cols} (world : World g configs active packs komi2 s)
    (white : WhiteTurn configs active packs) {i : Fin count} (chosen : i ∈ active)
    (running : (configs i).stopped (packs i).position = false) :
    ∃ child : Pack (configs i),
      World g configs active (replace configs packs i child) komi2 s ∧
      child.position.toMove = .black ∧
      (configs i).stopped child.position = false := by
  let next : Position rows cols := { (packs i).position with toMove := .black }
  have step : (configs i).play? (packs i).position .pass = some next := by
    simp [Config.play?, running, (world.related i chosen).valid, white i chosen, next]
  obtain ⟨child, samePosition⟩ := white_child (packs i) (white i chosen) step
  refine ⟨child, ?_, ?_, ?_⟩
  · refine ⟨world.playing, world.valid, world.holds, ?_, world.enclosure, world.separate,
      world.disjoint, world.protection, world.passes, world.continues, world.enough⟩
    intro j activeJ
    by_cases same : j = i
    · subst j
      rw [replace_same, samePosition]
      exact ⟨(world.related i chosen).valid, (world.related i chosen).white,
        (world.related i chosen).black, (world.related i chosen).boundary⟩
    · rw [replace_other configs packs i j child same]
      exact world.related j activeJ
  · rw [samePosition]
  · rw [samePosition]
    exact running

#print axioms black_reply_world
#print axioms white_outside_world
#print axioms white_inside_world
#print axioms white_pass_world
#print axioms simulated_white_pass
end GoFormal.RegionWorldMoves
