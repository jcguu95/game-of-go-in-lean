import GoFormal.RegionBlackBridge

/-! Actual placements outside a region leave its local state unchanged.
This is the concrete independence fact required when White and Black move in
different regions; it is not an assumed property of a global simulation. -/
namespace GoFormal.RegionOutside
open PureEyeFamily LocalRegion RegionCorrespondence RegionInterior RegionWhiteBridge
variable {rows cols : Nat}

theorem placement_outside_related {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (empty : b played = none) (outside : played ∉ c.region) (color : Color) :
    Related c s (b.set played (some color)) := by
  refine ⟨related.valid, ?_, ?_, ?_⟩
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    simpa [Board.set, different] using related.white p inside
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    simpa [Board.set, different] using related.black p inside
  · intro p inside q adjacent beyond
    have old := related.boundary p inside q adjacent beyond
    have different : q ≠ played := by
      intro same
      rw [same, empty] at old
      cases old
    simpa [Board.set, different] using old

private theorem chain_fill_inside {c : Config rows cols} {s : Position rows cols}
    (valid : c.valid s) {seed p : Point rows cols} (occupied : seed ∈ s.fills)
    (member : p ∈ chain s.fills seed) : p ∈ c.region := by
  let mask : Board rows cols := fun q => if q ∈ s.fills then some .black else none
  have root : mask seed = some .black := by simp [mask, occupied]
  have color : mask p = some .black := (mask.component_color member).symm.trans root
  have fill : p ∈ s.fills := by by_contra absent; simp [mask, absent] at color
  exact valid.2.1 fill

theorem black_fill_survives_white_outside {g : Geometry rows cols} {c : Config rows cols}
    {s : Position rows cols} {b : Board rows cols} (related : Related c s b)
    (enclosure : Enclosure g c b) {played p : Point rows cols} (empty : b played = none)
    (outside : played ∉ c.region) (fill : p ∈ s.fills) :
    b.placeAndCapture .white played p = some .black := by
  by_cases connected : p ∈ c.connected s
  · exact connected_survives related enclosure empty connected
  · have placement := placement_outside_related related empty outside .white
    have notCaptured : p ∉ (b.set played (some .white)).capturedBy .white played := by
      intro captured
      obtain ⟨q, near, member⟩ := Finset.mem_biUnion.mp captured
      split at member
      · have same := (b.set played (some .white)).component_eq_of_mem member
        have qMember : q ∈ (b.set played (some .white)).component p := by
          rw [same]
          exact (b.set played (some .white)).root_mem_flood q _
        rw [global_interior_chain_eq placement enclosure.complete fill connected,
          interior_chain_eq fill connected] at qMember
        have qInside := chain_fill_inside related.valid fill qMember
        have black := related.boundary q qInside played
          (adjacent_symm (Finset.mem_filter.mp near).2) outside
        rw [empty] at black
        cases black
      · simp at member
    have different : p ≠ played := fun same => outside (same ▸ related.valid.2.1 fill)
    dsimp only [Board.placeAndCapture]
    rw [Board.erase, ite_eq_right notCaptured]
    simpa [Board.set, different] using (related.black p (related.valid.2.1 fill)).mpr fill

private theorem old_color_of_capture_board {b : Board rows cols} {mover color : Color}
    {played p : Point rows cols} (different : p ≠ played)
    (occupied : b.placeAndCapture mover played p = some color) : b p = some color := by
  by_cases removed : p ∈ (b.set played (some mover)).capturedBy mover played
  · have empty := (b.set played (some mover)).erase_mem removed
    change b.placeAndCapture mover played p = none at empty
    rw [empty] at occupied
    cases occupied
  · have observed := occupied
    change ((b.set played (some mover)).erase
      ((b.set played (some mover)).capturedBy mover played)) p = some color at observed
    rw [Board.erase, ite_eq_right removed] at observed
    simpa [Board.set, different] using observed

theorem white_outside_related {g : Geometry rows cols} {c : Config rows cols}
    {s : Position rows cols} {b : Board rows cols} (related : Related c s b)
    (enclosure : Enclosure g c b) {played : Point rows cols} (empty : b played = none)
    (outside : played ∉ c.region) : Related c s (b.placeAndCapture .white played) := by
  refine ⟨related.valid, ?_, ?_, ?_⟩
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    constructor
    · intro occupied
      exact (related.white p inside).mp (old_color_of_capture_board different occupied)
    · intro white
      exact Board.placeAndCapture_retains_own empty ((related.white p inside).mpr white)
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    constructor
    · intro occupied
      exact (related.black p inside).mp (old_color_of_capture_board different occupied)
    · intro fill
      exact black_fill_survives_white_outside related enclosure empty outside fill
  · intro p inside q adjacent beyond
    have wall := enclosure.boundary p inside q adjacent beyond
    exact protected_survives_opponent_capture enclosure.holds (Finset.mem_union_left _ wall)
      (wall_color enclosure.holds wall) empty

private theorem white_not_captured_outside {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played p : Point rows cols}
    (empty : b played = none) (outside : played ∉ c.region) (white : p ∈ s.white) :
    p ∉ (b.set played (some .black)).capturedBy .black played := by
  have placement := placement_outside_related related empty outside .black
  intro captured
  obtain ⟨q, near, member⟩ := Finset.mem_biUnion.mp captured
  split at member
  · have same := (b.set played (some .black)).component_eq_of_mem member
    have qMember : q ∈ (b.set played (some .black)).component p := by
      rw [same]
      exact (b.set played (some .black)).root_mem_flood q _
    rw [white_chain_eq placement white] at qMember
    let mask : Board rows cols := fun r => if r ∈ s.white then some .black else none
    have root : mask p = some .black := by simp [mask, white]
    have color : mask q = some .black := (mask.component_color qMember).symm.trans root
    have qWhite : q ∈ s.white := by by_contra absent; simp [mask, absent] at color
    have black := related.boundary q (related.valid.1 qWhite) played
      (adjacent_symm (Finset.mem_filter.mp near).2) outside
    rw [empty] at black
    cases black
  · simp at member

theorem black_outside_related {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (empty : b played = none) (outside : played ∉ c.region) :
    Related c s (b.placeAndCapture .black played) := by
  refine ⟨related.valid, ?_, ?_, ?_⟩
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    constructor
    · intro occupied
      exact (related.white p inside).mp (old_color_of_capture_board different occupied)
    · intro white
      have retained := white_not_captured_outside related empty outside white
      dsimp only [Board.placeAndCapture]
      rw [Board.erase, ite_eq_right retained]
      simpa [Board.set, different] using (related.white p inside).mpr white
  · intro p inside
    have different : p ≠ played := fun same => outside (same ▸ inside)
    constructor
    · intro occupied
      exact (related.black p inside).mp (old_color_of_capture_board different occupied)
    · intro fill
      exact Board.placeAndCapture_retains_own empty ((related.black p inside).mpr fill)
  · intro p inside q adjacent beyond
    exact Board.placeAndCapture_retains_own empty (related.boundary p inside q adjacent beyond)

#print axioms black_fill_survives_white_outside
#print axioms white_outside_related
#print axioms black_outside_related
end GoFormal.RegionOutside
