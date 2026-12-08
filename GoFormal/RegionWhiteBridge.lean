import GoFormal.RegionInterior

/-! A legal global White placement in a running region is covered by a
successful local certificate. Actual protected walls and the conservative
interior-capture failure rule together prove that all Black fills survive. -/
namespace GoFormal.RegionWhiteBridge
open PureEyeFamily LocalRegion RegionCorrespondence RegionInterior RegionPromotion
variable {rows cols : Nat}

structure Enclosure (g : Geometry rows cols) (c : Config rows cols) (b : Board rows cols) : Prop where
  holds : Holds g .black b
  boundary : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → q ∈ g.wall
  anchors : ∀ p ∈ c.anchors, ∃ q ∈ g.wall, Adjacent p q
  complete : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → p ∈ c.anchors

theorem connected_survives {g : Geometry rows cols} {c : Config rows cols}
    {s : Position rows cols} {b : Board rows cols} (related : Related c s b)
    (enclosure : Enclosure g c b) {played p : Point rows cols}
    (empty : b played = none) (connected : p ∈ c.connected s) :
    b.placeAndCapture .white played p = some .black := by
  have expanded := connected_subset enclosure.holds
    (fun q member => (related.black q (related.valid.2.1 member)).mpr member)
    enclosure.anchors connected
  obtain ⟨core, chosen, inside⟩ := Finset.mem_biUnion.mp expanded
  obtain ⟨old, oldChosen, equal⟩ := Finset.mem_image.mp chosen
  subst core
  exact core_chain_survives_opponent_capture enclosure.holds oldChosen empty inside

private theorem surviving_not_captured {b : Board rows cols} {played p : Point rows cols}
    (survives : b.placeAndCapture .white played p = some .black) :
    p ∉ (b.set played (some .white)).capturedBy .white played := by
  intro captured
  have erased := (b.set played (some .white)).erase_mem captured
  change b.placeAndCapture .white played p = none at erased
  rw [survives] at erased
  cases erased

/-- Local nonfailure excludes every actual Black capture, including captures
whose chains would otherwise extend outside the region. -/
theorem no_actual_capture {g : Geometry rows cols} {c : Config rows cols}
    {s : Position rows cols} {b : Board rows cols} (related : Related c s b)
    (enclosure : Enclosure g c b) {played : Point rows cols} (vacant : played ∈ c.empty s)
    (noLocal : captured played (s.fills \ c.connected s)
      (c.empty { s with white := insert played s.white }) = ∅) :
    (b.set played (some .white)).capturedBy .white played = ∅ := by
  have placement := white_placement_related related vacant
  have empty := (empty_iff related (Finset.mem_sdiff.mp vacant).1).mpr vacant
  have impossible : ∀ p, p ∉ (b.set played (some .white)).capturedBy .white played := by
    intro p removed
    obtain ⟨q, near, member⟩ := Finset.mem_biUnion.mp removed
    split at member
    · rename_i condition
      have qCaptured : q ∈ (b.set played (some .white)).capturedBy .white played :=
        Finset.mem_biUnion.mpr ⟨q, near, by
          rw [ite_eq_left condition]
          exact (b.set played (some .white)).root_mem_flood q _⟩
      by_cases inside : q ∈ c.region
      · have different : q ≠ played := by
          intro same
          simp [same, Board.set_self, Color.other] at condition
        have black : b q = some .black := by
          simpa [Board.set, different, Color.other] using condition.1
        have fill := (related.black q inside).mp black
        by_cases connected : q ∈ c.connected s
        · exact surviving_not_captured (connected_survives related enclosure empty connected) qCaptured
        · have capturedHere := actual_interior_capture_local placement enclosure.complete fill connected qCaptured
          change q ∈ captured played (s.fills \ c.connected s)
            (c.empty { s with white := insert played s.white }) at capturedHere
          rw [noLocal] at capturedHere
          simp at capturedHere
      · have wall := enclosure.boundary played (Finset.mem_sdiff.mp vacant).1 q
          (Finset.mem_filter.mp near).2 inside
        have survives := protected_survives_opponent_capture enclosure.holds
          (Finset.mem_union_left _ wall) (wall_color enclosure.holds wall) empty
        exact surviving_not_captured survives qCaptured
    · simp at member
  apply Finset.ext
  intro p
  simp [impossible p]

/-- Complete response coverage, actual suicide checking and actual captures
are related without assuming that the local strategy is globally executable. -/
theorem global_white_reply {g : Geometry rows cols} {c : Config rows cols}
    {regionState : Position rows cols} {s t : State rows cols} {n : Nat}
    (related : Related c regionState s.board) (enclosure : Enclosure g c s.board)
    (certificate : c.spec.Certificate .black (fun result => result = true) regionState n)
    (running : c.stopped regionState = false) (localWhite : regionState.toMove = .white)
    (globalWhite : s.toMove = .white) {played : Point rows cols}
    (inside : played ∈ c.region) (step : s.play? Rules.sanko (.place played) = some t) :
    ∃ next, c.play? regionState (.place played) = some next ∧ Related c next t.board ∧
      ∀ q ∈ regionState.fills, t.board q = some .black := by
  have facts := State.sanko_stone_facts step
  have vacant := (empty_iff related inside).mp facts.empty
  have noLocal : captured played (regionState.fills \ c.connected regionState)
      (c.empty { regionState with white := insert played regionState.white }) = ∅ := by
    by_contra nonempty
    have nonemptyCalc : captured played (regionState.fills \ c.connected regionState)
        (c.region \ insert played (regionState.white ∪ regionState.fills)) ≠ ∅ := by
      simpa [Config.empty] using nonempty
    have failure : c.play? regionState (.place played) = some
        { regionState with white := insert played regionState.white, toMove := .black, failed := true } := by
      simp [Config.play?, running, related.valid, localWhite, vacant, nonemptyCalc]
    have impossible := certificate_white_step_not_failed certificate localWhite failure
    cases impossible
  have noCapture := no_actual_capture related enclosure vacant noLocal
  have board : t.board = s.board.set played (some .white) := by
    rw [facts.board, globalWhite]
    dsimp only [Board.placeAndCapture]
    rw [noCapture]
    funext q
    simp [Board.erase]
  have placement := white_placement_related related vacant
  have hasLiberty := facts.liberty
  rw [board] at hasLiberty
  have actualLiberties := white_liberties_eq placement
    (seed := played) (Finset.mem_insert_self _ _)
  rw [actualLiberties] at hasLiberty
  have notSuicide := Finset.ne_empty_iff_nonempty.mpr hasLiberty
  have noLocalCalc : captured played (regionState.fills \ c.connected regionState)
      (c.region \ insert played (regionState.white ∪ regionState.fills)) = ∅ := by
    simpa [Config.empty] using noLocal
  have notSuicideCalc : liberties (chain (insert played regionState.white) played)
      (c.region \ insert played (regionState.white ∪ regionState.fills)) ≠ ∅ := by
    simpa [Config.empty] using notSuicide
  let next : Position rows cols := { regionState with white := insert played regionState.white, toMove := .black }
  have localStep : c.play? regionState (.place played) = some next := by
    simp [Config.play?, running, related.valid, localWhite, vacant, noLocalCalc, notSuicideCalc, next]
  refine ⟨next, localStep, ?_, ?_⟩
  · rw [board]
    exact ⟨placement.valid, placement.white, placement.black, placement.boundary⟩
  · intro q fill
    rw [board]
    exact (placement.black q (related.valid.2.1 fill)).mpr fill

#print axioms connected_survives
#print axioms no_actual_capture
#print axioms global_white_reply
end GoFormal.RegionWhiteBridge
