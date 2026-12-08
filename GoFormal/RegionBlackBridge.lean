import GoFormal.RegionWhiteBridge

/-! Black's selected local placements must be legal actual Go moves. The
proof uses exact capture correspondence, actual wall reserves or interior
liberties, and a fresh placed point supplied by historical protection. -/
namespace GoFormal.RegionBlackBridge
open PureEyeFamily LocalRegion RegionCorrespondence RegionInterior RegionPromotion RegionWhiteBridge
variable {rows cols : Nat}

theorem holds_after_black_outside {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) {played : Point rows cols} (empty : b played = none)
    (outside : played ∉ g.territory) : Holds g .black (b.placeAndCapture .black played) := by
  constructor
  · intro core chosen
    have old := holds.1 core chosen
    refine ⟨Board.placeAndCapture_retains_own empty old.1, ?_⟩
    exact old.2.trans (Board.component_subset_of_stones old.1
      (fun _ occupied => Board.placeAndCapture_retains_own empty occupied))
  · intro room chosen
    obtain ⟨p, inside, vacant⟩ := holds.2 room chosen
    have different : p ≠ played := by
      intro same
      exact outside (same ▸ Finset.mem_biUnion.mpr ⟨room, chosen, inside⟩)
    exact ⟨p, inside, Board.placeAndCapture_empty_of_other vacant different⟩

private def blackNext (c : Config rows cols) (s : Position rows cols) (p : Point rows cols) :
    Position rows cols :=
  let placed : Position rows cols := { s with fills := insert p s.fills }
  { placed with white := s.white \ captured p s.white (c.empty placed), toMove := .white }

private theorem selected_conditions {c : Config rows cols} {s u : Position rows cols}
    (valid : c.valid s) (running : c.stopped s = false) (black : s.toMove = .black)
    {played : Point rows cols} (step : c.play? s (.place played) = some u) :
    played ∈ c.empty s ∧ u = blackNext c s played ∧
      ¬(Disjoint (chain u.fills played) c.anchors ∧
        liberties (chain u.fills played) (c.empty u) = ∅) := by
  have vacant : played ∈ c.empty s := by
    by_contra absent
    simp [Config.play?, running, valid, black, absent] at step
  have allowed : ¬(c.allowInterior = false ∧ played ∉ c.anchors ∧ played ∉ adjacentTo s.fills) := by
    have reduced := step
    simp [Config.play?, running, valid, black, vacant] at reduced
    rintro ⟨noInterior, noAnchor, noAdjacent⟩
    exact noAdjacent (reduced.1 noInterior noAnchor)
  have inside := (Finset.mem_sdiff.mp vacant).1
  have absent := (Finset.mem_sdiff.mp vacant).2
  have noWhite : played ∉ s.white := fun member => absent (Finset.mem_union_left _ member)
  have noBlack : played ∉ s.fills := fun member => absent (Finset.mem_union_right _ member)
  have normal : c.play? s (.place played) =
      if Disjoint (chain (blackNext c s played).fills played) c.anchors ∧
          liberties (chain (blackNext c s played).fills played) (c.empty (blackNext c s played)) = ∅
      then none else some (blackNext c s played) := by
    simp [Config.play?, running, valid, black, allowed, blackNext, Config.empty, inside, noWhite, noBlack]
  rw [normal] at step
  split at step
  · simp at step
  · rename_i notSuicide
    have same : u = blackNext c s played := (Option.some.inj step).symm
    subst u
    exact ⟨vacant, rfl, notSuicide⟩

private theorem connected_of_anchor_hit {c : Config rows cols} {s : Position rows cols}
    {seed : Point rows cols} (fill : seed ∈ s.fills)
    (hit : ¬Disjoint (chain s.fills seed) c.anchors) : seed ∈ c.connected s := by
  obtain ⟨q, member, anchor⟩ := Finset.not_disjoint_iff.mp hit
  let mask : Board rows cols := fun p => if p ∈ s.fills then some .black else none
  have root : mask seed = some .black := by simp [mask, fill]
  have color : mask q = some .black := (mask.component_color member).symm.trans root
  have qFill : q ∈ s.fills := by by_contra absent; simp [mask, absent] at color
  have reverse : seed ∈ chain s.fills q :=
    (mask.mem_component_iff q seed).mpr ((mask.mem_component_iff seed q).mp member).symm
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_inter.mpr ⟨qFill, anchor⟩, reverse⟩

private theorem unconnected_of_no_anchor {c : Config rows cols} {s : Position rows cols}
    {seed : Point rows cols} (disjoint : Disjoint (chain s.fills seed) c.anchors) :
    seed ∉ c.connected s := by
  intro connected
  obtain ⟨q, anchor, member⟩ := Finset.mem_biUnion.mp connected
  let mask : Board rows cols := fun p => if p ∈ s.fills then some .black else none
  have reverse : q ∈ chain s.fills seed :=
    (mask.mem_component_iff seed q).mpr ((mask.mem_component_iff q seed).mp member).symm
  exact Finset.disjoint_left.mp disjoint reverse (Finset.mem_inter.mp anchor).2

theorem selected_black_liberty {g : Geometry rows cols} {c : Config rows cols}
    {s u : Position rows cols} {b : Board rows cols} (related : Related c s b)
    (enclosure : Enclosure g c b) (separate : Disjoint c.region g.territory)
    (running : c.stopped s = false) (black : s.toMove = .black)
    {played : Point rows cols} (step : c.play? s (.place played) = some u) :
    ((b.placeAndCapture .black played).liberties
      ((b.placeAndCapture .black played).component played)).Nonempty := by
  obtain ⟨vacant, same, notSuicide⟩ := selected_conditions related.valid running black step
  have after : Related c u (b.placeAndCapture .black played) := by
    rw [same]
    exact black_capture_related related vacant
  have fill : played ∈ u.fills := by simp [same, blackNext]
  by_cases disjoint : Disjoint (chain u.fills played) c.anchors
  · have unconnected := unconnected_of_no_anchor disjoint
    have localLiberty : (liberties (chain u.fills played) (c.empty u)).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (fun noLib => notSuicide ⟨disjoint, noLib⟩)
    rw [global_interior_liberties_eq after enclosure.complete fill unconnected,
      interior_chain_eq fill unconnected]
    exact localLiberty
  · have connected := connected_of_anchor_hit fill disjoint
    have empty := (empty_iff related (Finset.mem_sdiff.mp vacant).1).mpr vacant
    have outside : played ∉ g.territory := fun member =>
      Finset.disjoint_left.mp separate (Finset.mem_sdiff.mp vacant).1 member
    have holds := holds_after_black_outside enclosure.holds empty outside
    have expanded := connected_subset holds
      (fun q member => (after.black q (after.valid.2.1 member)).mpr member)
      enclosure.anchors connected
    obtain ⟨core, chosen, inside⟩ := Finset.mem_biUnion.mp expanded
    obtain ⟨old, oldChosen, equal⟩ := Finset.mem_image.mp chosen
    subst core
    obtain ⟨p, _, liberty, _, _⟩ := two_liberties holds oldChosen
    have component := (b.placeAndCapture .black played).component_eq_of_mem inside
    rw [component]
    exact ⟨p, liberty⟩

/-- Every selected local Black fill produces a legal PSK-fresh global move
with matching local state, preserved pure reserves and preserved history. -/
theorem global_black_reply {g : Geometry rows cols} {c : Config rows cols}
    {regionState next : Position rows cols} {s : State rows cols}
    (related : Related c regionState s.board) (enclosure : Enclosure g c s.board)
    (separate : Disjoint c.region g.territory) (running : c.stopped regionState = false)
    (localBlack : regionState.toMove = .black) (globalBlack : s.toMove = .black)
    (playing : s.phase = .playing) (history : s.territoryProtected .black c.region)
    {played : Point rows cols} (localStep : c.play? regionState (.place played) = some next) :
    ∃ t, s.play? Rules.sanko (.place played) = some t ∧ Related c next t.board ∧
      Holds g .black t.board ∧ t.territoryProtected .black c.region ∧
      t.consecutivePasses = 0 ∧ t.toMove = .white := by
  obtain ⟨vacant, same, _⟩ := selected_conditions related.valid running localBlack localStep
  have inside := (Finset.mem_sdiff.mp vacant).1
  have empty := (empty_iff related inside).mpr vacant
  have liberty := selected_black_liberty related enclosure separate running localBlack localStep
  have actualLiberty : ((s.board.placeAndCapture s.toMove played).liberties
      ((s.board.placeAndCapture s.toMove played).component played)).Nonempty := by
    simpa [globalBlack] using liberty
  have stone := State.stone_result_sanko_of_liberty empty actualLiberty
  have sourceHistory : s.territoryProtected s.toMove c.region := by simpa [globalBlack] using history
  have legal : s.Legal Rules.sanko (.place played) := by
    exact ⟨_, State.legal_place_of_territory_protected s playing sourceHistory inside empty
      stone (Board.placeAndCapture_played s.board s.toMove played)⟩
  obtain ⟨t, step⟩ := legal
  have facts := State.sanko_stone_facts step
  have board : t.board = s.board.placeAndCapture .black played := by rw [facts.board, globalBlack]
  have outside : played ∉ g.territory := fun member => Finset.disjoint_left.mp separate inside member
  refine ⟨t, step, ?_, ?_, ?_, facts.passes, ?_⟩
  · rw [board, same]
    exact black_capture_related related vacant
  · rw [board]
    exact holds_after_black_outside enclosure.holds empty outside
  · apply State.sanko_step_territory_protected playing history step
    intro p _ occupied
    rw [board]
    exact Board.placeAndCapture_retains_own empty occupied
  · simpa [globalBlack, Color.other] using facts.toMove

#print axioms selected_black_liberty
#print axioms global_black_reply
end GoFormal.RegionBlackBridge
