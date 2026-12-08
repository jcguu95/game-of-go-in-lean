import GoFormal.PureEyePreservation
import GoFormal.LocalRegion

/-! Exact local/global chain and capture correspondence in a Black-enclosed
region. The boundary is an actual board condition, not a virtual-wall promise.
Strategy composition and preservation of this relation are separate obligations. -/
namespace GoFormal.RegionCorrespondence
open LocalRegion
variable {rows cols : Nat}

structure Related (c : Config rows cols) (s : Position rows cols) (b : Board rows cols) : Prop where
  valid : c.valid s
  white : ∀ p ∈ c.region, b p = some .white ↔ p ∈ s.white
  black : ∀ p ∈ c.region, b p = some .black ↔ p ∈ s.fills
  boundary : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → b q = some .black

theorem empty_iff {c : Config rows cols} {s : Position rows cols} {b : Board rows cols}
    (related : Related c s b) {p : Point rows cols} (inside : p ∈ c.region) :
    b p = none ↔ p ∈ c.empty s := by
  simp only [Config.empty, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro empty
    refine ⟨inside, ?_⟩
    rintro (white | black)
    · have occupied := (related.white p inside).mpr white
      rw [empty] at occupied
      cases occupied
    · have occupied := (related.black p inside).mpr black
      rw [empty] at occupied
      cases occupied
  · rintro ⟨_, vacant⟩
    cases occupied : b p with
    | none => rfl
    | some color =>
      cases color with
      | white => exact False.elim (vacant (Or.inl ((related.white p inside).mp occupied)))
      | black => exact False.elim (vacant (Or.inr ((related.black p inside).mp occupied)))

/-- The intermediate board after a Black placement has exactly one new local
fill. Captures are deliberately not performed yet, matching the actual engine. -/
theorem black_placement_related {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (vacant : played ∈ c.empty s) :
    Related c { s with fills := insert played s.fills }
      (b.set played (some .black)) := by
  obtain ⟨inside, empty⟩ := Finset.mem_sdiff.mp vacant
  have noWhite : played ∉ s.white := fun h => empty (Finset.mem_union_left _ h)
  have noBlack : played ∉ s.fills := fun h => empty (Finset.mem_union_right _ h)
  refine ⟨⟨related.valid.1, Finset.insert_subset inside related.valid.2.1, ?_⟩, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro p white black
    rcases Finset.mem_insert.mp black with same | old
    · subst p
      exact noWhite white
    · exact Finset.disjoint_left.mp related.valid.2.2 white old
  · intro p member
    by_cases same : p = played
    · subst p
      simp [Board.set_self, noWhite]
    · simpa [Board.set, same] using related.white p member
  · intro p member
    by_cases same : p = played
    · subst p
      simp [Board.set_self]
    · simpa [Board.set, same] using related.black p member
  · intro p member q adjacent outside
    have different : q ≠ played := by
      intro same
      exact outside (same.symm ▸ inside)
    simpa [Board.set, different] using related.boundary p member q adjacent outside

theorem white_placement_related {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (vacant : played ∈ c.empty s) :
    Related c { s with white := insert played s.white }
      (b.set played (some .white)) := by
  obtain ⟨inside, empty⟩ := Finset.mem_sdiff.mp vacant
  have noBlack : played ∉ s.fills := fun h => empty (Finset.mem_union_right _ h)
  refine ⟨⟨Finset.insert_subset inside related.valid.1, related.valid.2.1, ?_⟩, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro p white black
    rcases Finset.mem_insert.mp white with same | old
    · subst p
      exact noBlack black
    · exact Finset.disjoint_left.mp related.valid.2.2 old black
  · intro p member
    by_cases same : p = played
    · subst p
      simp [Board.set_self]
    · simpa [Board.set, same] using related.white p member
  · intro p member
    by_cases same : p = played
    · subst p
      simp [Board.set_self, noBlack]
    · simpa [Board.set, same] using related.black p member
  · intro p member q adjacent outside
    have different : q ≠ played := by intro same; exact outside (same.symm ▸ inside)
    simpa [Board.set, different] using related.boundary p member q adjacent outside

private theorem white_component_inside {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {seed : Point rows cols}
    (occupied : seed ∈ s.white) : b.component seed ⊆ c.region := by
  apply HealthyRooms.opponent_component_in_room
    (core := Finset.univ.filter (fun p => b p = some Color.black))
  · intro p inside q adjacent outside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, related.boundary p inside q adjacent outside⟩
  · intro p member
    exact (Finset.mem_filter.mp member).2
  · exact related.valid.1 occupied
  · exact (related.white seed (related.valid.1 occupied)).mpr occupied

/-- White connectivity in the real board equals the local stone-mask flood,
including arbitrary White chains elsewhere on the global board. -/
theorem white_chain_eq {c : Config rows cols} {s : Position rows cols} {b : Board rows cols}
    (related : Related c s b) {seed : Point rows cols} (occupied : seed ∈ s.white) :
    b.component seed = chain s.white seed := by
  let mask : Board rows cols := fun p => if p ∈ s.white then some .black else none
  have confined := white_component_inside related occupied
  have whiteSeed := (related.white seed (related.valid.1 occupied)).mpr occupied
  have blackSeed : mask seed = some .black := by simp [mask, occupied]
  apply Finset.Subset.antisymm
  · apply Board.component_subset_of_component_retained (color := .black)
    intro p member
    have white : b p = some .white := (b.component_color member).symm.trans whiteSeed
    have inWhite := (related.white p (confined member)).mp white
    simp [inWhite]
  · apply Board.component_subset_of_component_retained (color := .white)
    intro p member
    have black : mask p = some .black := (mask.component_color member).symm.trans blackSeed
    have inWhite : p ∈ s.white := by
      by_contra absent
      simp [mask, absent] at black
    exact (related.white p (related.valid.1 inWhite)).mpr inWhite

/-- Every actual liberty of a confined White chain is a local empty point,
and every local liberty is an actual liberty. -/
theorem white_liberties_eq {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {seed : Point rows cols}
    (occupied : seed ∈ s.white) :
    b.liberties (b.component seed) = liberties (chain s.white seed) (c.empty s) := by
  have confined := white_component_inside related occupied
  rw [white_chain_eq related occupied]
  apply Finset.ext
  intro p
  simp only [Board.liberties, LocalRegion.liberties, adjacentTo, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_biUnion, Board.neighbors]
  constructor
  · rintro ⟨vacant, q, member, adjacent⟩
    have qInside : q ∈ c.region := by
      rw [← white_chain_eq related occupied] at member
      exact confined member
    have inside : p ∈ c.region := by
      by_contra outside
      have black := related.boundary q qInside p adjacent outside
      rw [vacant] at black
      cases black
    exact ⟨(empty_iff related inside).mp vacant, q, member,
      adjacent⟩
  · rintro ⟨empty, q, member, adjacent⟩
    exact ⟨(empty_iff related (Finset.mem_sdiff.mp empty).1).mpr empty,
      q, member, adjacent⟩

/-- The enemy-capture operation agrees exactly with the local operation.
This is a board theorem; use it on the intermediate board after Black places. -/
theorem captured_white_eq {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (inside : played ∈ c.region) :
    b.capturedBy .black played = captured played s.white (c.empty s) := by
  apply Finset.ext
  intro p
  constructor
  · intro member
    obtain ⟨q, near, captured⟩ := Finset.mem_biUnion.mp member
    split at captured
    · rename_i condition
      have qInside : q ∈ c.region := by
        by_contra outside
        have black := related.boundary played inside q (Finset.mem_filter.mp near).2 outside
        simp [black, Color.other] at condition
      have white := (related.white q qInside).mp condition.1
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_inter.mpr ⟨near, white⟩, ?_⟩
      have noLib : liberties (chain s.white q) (c.empty s) = ∅ := by
        rw [← white_liberties_eq related white]
        exact condition.2
      rw [ite_eq_left noLib, ← white_chain_eq related white]
      exact captured
    · simp at captured

  · intro member
    obtain ⟨q, near, captured⟩ := Finset.mem_biUnion.mp member
    obtain ⟨adjacent, white⟩ := Finset.mem_inter.mp near
    split at captured
    · rename_i noLib
      refine Finset.mem_biUnion.mpr ⟨q, adjacent, ?_⟩
      have condition : b q = some Color.black.other ∧ b.liberties (b.component q) = ∅ := by
        refine ⟨(related.white q (related.valid.1 white)).mpr white, ?_⟩
        rw [white_liberties_eq related white]
        exact noLib
      rw [ite_eq_left condition, white_chain_eq related white]
      exact captured
    · simp at captured

/-- Black's actual placement-and-capture board has precisely the local fill
and White-removal masks. No static winner Boolean is used in this relation. -/
theorem black_capture_related {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b) {played : Point rows cols}
    (vacant : played ∈ c.empty s) :
    let placed : Position rows cols := { s with fills := insert played s.fills }
    let removed := captured played s.white (c.empty placed)
    Related c { placed with white := s.white \ removed, toMove := .white }
      (b.placeAndCapture .black played) := by
  let placed : Position rows cols := { s with fills := insert played s.fills }
  let removed := captured played s.white (c.empty placed)
  have placement := black_placement_related related vacant
  have captures : (b.set played (some .black)).capturedBy .black played = removed :=
    captured_white_eq placement (Finset.mem_sdiff.mp vacant).1
  change Related c { placed with white := s.white \ removed, toMove := .white }
    (b.placeAndCapture .black played)
  refine ⟨⟨?_, placement.valid.2.1, ?_⟩, ?_, ?_, ?_⟩
  · exact Finset.sdiff_subset.trans related.valid.1
  · exact placement.valid.2.2.mono_left Finset.sdiff_subset
  · intro p inside
    change (b.set played (some .black)).erase
      ((b.set played (some .black)).capturedBy .black played) p = some .white ↔
      p ∈ s.white \ removed
    rw [captures]
    by_cases captured : p ∈ removed
    · simp [Board.erase, captured]
    · simpa [Board.erase, captured] using placement.white p inside
  · intro p inside
    change (b.set played (some .black)).erase
      ((b.set played (some .black)).capturedBy .black played) p = some .black ↔
      p ∈ placed.fills
    by_cases captured : p ∈ (b.set played (some .black)).capturedBy .black played
    · have white := Board.capturedBy_color captured
      have absent : p ∉ placed.fills := by
        intro fill
        have black := (placement.black p inside).mpr fill
        simp [black, Color.other] at white
      simp [Board.erase, captured, absent]
    · simpa [Board.erase, captured, placed] using placement.black p inside
  · intro p inside q adjacent outside
    exact Board.erase_capturedBy_own (placement.boundary p inside q adjacent outside)

#print axioms white_chain_eq
#print axioms white_liberties_eq
#print axioms captured_white_eq
#print axioms black_capture_related
end GoFormal.RegionCorrespondence
