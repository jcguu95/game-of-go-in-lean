import GoFormal.PureEyeStrategy
import GoFormal.LocalRegion

/-! A ready local region can enlarge an actual pure-eye family. This proves
geometry and score-continuation facts; the local/global move bridge is separate. -/
namespace GoFormal.RegionPromotion
open PureEyeFamily LocalRegion
variable {rows cols : Nat}

/-- Replace witness stone subsets by the actual owner components of their seeds. -/
def expandedCore (b : Board rows cols) (core : Core rows cols) : Core rows cols :=
  ⟨core.seed, b.component core.seed⟩

def expandedCores (g : Geometry rows cols) (b : Board rows cols) : Finset (Core rows cols) :=
  g.cores.image (expandedCore b)

def expandedWall (g : Geometry rows cols) (b : Board rows cols) : Finset (Point rows cols) :=
  (expandedCores g b).biUnion Core.stones

theorem wall_subset {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) : g.wall ⊆ expandedWall g b := by
  intro p member
  obtain ⟨core, chosen, inside⟩ := Finset.mem_biUnion.mp member
  exact Finset.mem_biUnion.mpr ⟨expandedCore b core,
    Finset.mem_image.mpr ⟨core, chosen, rfl⟩, (holds.1 core chosen).2 inside⟩

theorem expanded_wall_color {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) {p : Point rows cols} (member : p ∈ expandedWall g b) :
    b p = some owner := by
  obtain ⟨core, chosen, inside⟩ := Finset.mem_biUnion.mp member
  obtain ⟨old, oldChosen, equal⟩ := Finset.mem_image.mp chosen
  subst core
  exact (b.component_color inside).symm.trans (holds.1 old oldChosen).1

/-- Local anchor-connected fill chains lift to actual protected global chains. -/
theorem connected_subset {g : Geometry rows cols} {b : Board rows cols}
    {c : Config rows cols} {s : Position rows cols} (holds : Holds g .black b)
    (fills : ∀ p ∈ s.fills, b p = some .black)
    (anchors : ∀ p ∈ c.anchors, ∃ q ∈ g.wall, Adjacent p q) :
    c.connected s ⊆ expandedWall g b := by
  intro p member
  obtain ⟨root, rootMember, inside⟩ := Finset.mem_biUnion.mp member
  obtain ⟨rootFill, rootAnchor⟩ := Finset.mem_inter.mp rootMember
  obtain ⟨q, qWall, adjacent⟩ := anchors root rootAnchor
  obtain ⟨core, coreChosen, qCore⟩ := Finset.mem_biUnion.mp qWall
  have coreFacts := holds.1 core coreChosen
  have rootIn : root ∈ b.component core.seed := b.component_closed (coreFacts.2 qCore)
    ⟨adjacent_symm adjacent, (wall_color holds qWall).trans (fills root rootFill).symm⟩
  let mask : Board rows cols := fun q => if q ∈ s.fills then some .black else none
  have maskRoot : mask root = some .black := by simp [mask, rootFill]
  have retained : ∀ q, mask q = some .black → b q = some .black := by
    intro q occupied
    by_cases member : q ∈ s.fills
    · exact fills q member
    · simp [mask, member] at occupied
  have lifted : p ∈ b.component root :=
    Board.component_subset_of_stones maskRoot retained inside
  have rootSame := b.component_eq_of_mem rootIn
  rw [rootSame] at lifted
  exact Finset.mem_biUnion.mpr ⟨expandedCore b core,
    Finset.mem_image.mpr ⟨core, coreChosen, rfl⟩, lifted⟩

structure ReadyRegion (g : Geometry rows cols) (b : Board rows cols) where
  config : Config rows cols
  position : Position rows cols
  ready : config.ready position
  fills : ∀ p ∈ position.fills, b p = some .black
  spaces : ∀ p ∈ config.region, p ∉ position.fills → b p = none
  anchors : ∀ p ∈ config.anchors, ∃ q ∈ g.wall, Adjacent p q
  boundary : ∀ p ∈ config.region, ∀ q, Adjacent p q → q ∉ config.region → q ∈ g.wall
  separate : Disjoint config.region g.territory

def ReadyRegion.residual {g : Geometry rows cols} {b : Board rows cols}
    (r : ReadyRegion g b) : Finset (Point rows cols) := r.config.region \ r.position.fills

theorem residual_boundary {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) {p q : Point rows cols}
    (inside : p ∈ r.residual) (adjacent : Adjacent p q) (outside : q ∉ r.residual) :
    q ∈ expandedWall g b := by
  have pRegion := (Finset.mem_sdiff.mp inside).1
  by_cases qRegion : q ∈ r.config.region
  · have qFill : q ∈ r.position.fills := by
      by_contra notFill
      exact outside (Finset.mem_sdiff.mpr ⟨qRegion, notFill⟩)
    exact connected_subset holds r.fills r.anchors (r.ready.2.1 qFill)
  · exact wall_subset holds (r.boundary p pRegion q adjacent qRegion)

theorem residual_vital {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) {p : Point rows cols}
    (inside : p ∈ r.residual) : ∃ q ∈ expandedWall g b, Adjacent p q := by
  have empty : p ∈ r.config.empty r.position := by
    simpa only [Config.empty, r.ready.1, Finset.empty_union, ReadyRegion.residual] using inside
  rcases Finset.mem_union.mp (r.ready.2.2 empty) with anchor | neighbor
  · obtain ⟨q, member, adjacent⟩ := r.anchors p anchor
    exact ⟨q, wall_subset holds member, adjacent⟩
  · obtain ⟨q, connected, adjacent⟩ := Finset.mem_biUnion.mp neighbor
    exact ⟨q, connected_subset holds r.fills r.anchors connected,
      adjacent_symm (Finset.mem_filter.mp adjacent).2⟩

/-- Empty residuals add no room; their entire region is already wall-connected. -/
def promotedRooms {g : Geometry rows cols} {b : Board rows cols} (r : ReadyRegion g b) :=
  if r.residual = ∅ then g.rooms else insert r.residual g.rooms

private theorem old_room_promoted {g : Geometry rows cols} {b : Board rows cols}
    (r : ReadyRegion g b) {room} (member : room ∈ g.rooms) : room ∈ promotedRooms r := by
  simp only [promotedRooms]
  split <;> simp_all

private theorem residual_separate {g : Geometry rows cols} {b : Board rows cols}
    (r : ReadyRegion g b) {room} (member : room ∈ g.rooms) : Disjoint r.residual room := by
  apply Finset.disjoint_left.mpr
  intro p inResidual inRoom
  exact Finset.disjoint_left.mp r.separate (Finset.mem_sdiff.mp inResidual).1
    (Finset.mem_biUnion.mpr ⟨room, member, inRoom⟩)

def promote {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) : Geometry rows cols where
  cores := expandedCores g b
  rooms := promotedRooms r
  separate := by
    intro a aRoom z zRoom different
    by_cases empty : r.residual = ∅
    · simp only [promotedRooms, ite_eq_left empty] at aRoom zRoom
      exact g.separate a aRoom z zRoom different
    · simp only [promotedRooms, ite_eq_right empty, Finset.mem_insert] at aRoom zRoom
      rcases aRoom with same | aOld
      · subst a
        rcases zRoom with same | zOld
        · exact False.elim (different same.symm)
        · exact residual_separate r zOld
      · rcases zRoom with same | zOld
        · subst z
          exact (residual_separate r aOld).symm
        · exact g.separate a aOld z zOld different
  boundary := by
    intro room chosen p inside q adjacent outside
    have cases : room ∈ g.rooms ∨ room = r.residual := by
      unfold promotedRooms at chosen
      split at chosen
      · exact Or.inl chosen
      · rcases Finset.mem_insert.mp chosen with same | old
        · exact Or.inr same
        · exact Or.inl old
    rcases cases with old | same
    · exact wall_subset holds (g.boundary room old p inside q adjacent outside)
    · subst room
      exact residual_boundary holds r inside adjacent outside
  vital := by
    intro room chosen p inside
    have cases : room ∈ g.rooms ∨ room = r.residual := by
      unfold promotedRooms at chosen
      split at chosen
      · exact Or.inl chosen
      · rcases Finset.mem_insert.mp chosen with same | old
        · exact Or.inr same
        · exact Or.inl old
    have neighbor : ∃ q ∈ expandedWall g b, Adjacent p q := by
      rcases cases with old | same
      · obtain ⟨core, coreChosen, q, qCore, adjacent⟩ := g.vital room old p inside
        exact ⟨q, wall_subset holds (Finset.mem_biUnion.mpr ⟨core, coreChosen, qCore⟩), adjacent⟩
      · subst room
        exact residual_vital holds r inside
    obtain ⟨q, member, adjacent⟩ := neighbor
    obtain ⟨core, chosen, member⟩ := Finset.mem_biUnion.mp member
    exact ⟨core, chosen, q, member, adjacent⟩
  eyes := by
    intro core chosen
    obtain ⟨old, oldChosen, equal⟩ := Finset.mem_image.mp chosen
    subst core
    obtain ⟨a, aRoom, z, zRoom, distinct, aVital, zVital⟩ := g.eyes old oldChosen
    refine ⟨a, old_room_promoted r aRoom, z, old_room_promoted r zRoom, distinct, ?_, ?_⟩
    · intro p member
      obtain ⟨q, qCore, adjacent⟩ := aVital p member
      exact ⟨q, (holds.1 old oldChosen).2 qCore, adjacent⟩
    · intro p member
      obtain ⟨q, qCore, adjacent⟩ := zVital p member
      exact ⟨q, (holds.1 old oldChosen).2 qCore, adjacent⟩

theorem promoted_holds {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) : Holds (promote holds r) .black b := by
  constructor
  · intro core chosen
    obtain ⟨old, oldChosen, equal⟩ := Finset.mem_image.mp chosen
    subst core
    exact ⟨(holds.1 old oldChosen).1, Finset.Subset.refl _⟩
  · intro room chosen
    change room ∈ promotedRooms r at chosen
    unfold promotedRooms at chosen
    split at chosen
    · exact holds.2 room chosen
    · rename_i nonempty
      rcases Finset.mem_insert.mp chosen with same | old
      · subst room
        obtain ⟨p, member⟩ := Finset.ne_empty_iff_nonempty.mp nonempty
        have facts := Finset.mem_sdiff.mp member
        exact ⟨p, member, r.spaces p facts.1 facts.2⟩
      · exact holds.2 room old

theorem region_secure {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) :
    r.config.region ⊆ (promote holds r).securePoints := by
  intro p member
  by_cases fill : p ∈ r.position.fills
  · exact Finset.mem_union_left _ (connected_subset holds r.fills r.anchors (r.ready.2.1 fill))
  · have residual := Finset.mem_sdiff.mpr ⟨member, fill⟩
    have nonempty : r.residual ≠ ∅ := Finset.ne_empty_of_mem residual
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.residual,
      by simp [promote, promotedRooms, nonempty], residual⟩)

/-- Promotion never needs historical protection outside the old rooms and
the original region. Enlarged core stones need no new room-fill history. -/
theorem promoted_territory_subset {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) :
    (promote holds r).territory ⊆ g.territory ∪ r.config.region := by
  intro p member
  obtain ⟨room, chosen, inside⟩ := Finset.mem_biUnion.mp member
  change room ∈ promotedRooms r at chosen
  unfold promotedRooms at chosen
  split at chosen
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨room, chosen, inside⟩)
  · rcases Finset.mem_insert.mp chosen with same | old
    · subst room
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mp inside).1
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨room, old, inside⟩)

theorem old_secure_subset {g : Geometry rows cols} {b : Board rows cols}
    (holds : Holds g .black b) (r : ReadyRegion g b) :
    g.securePoints ⊆ (promote holds r).securePoints := by
  intro p member
  rcases Finset.mem_union.mp member with wall | territory
  · exact Finset.mem_union_left _ (wall_subset holds wall)
  · obtain ⟨room, chosen, inside⟩ := Finset.mem_biUnion.mp territory
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨room, old_room_promoted r chosen, inside⟩)

/-- The ready predicate is connected to a complete actual Go strategy, not
treated as a final score. The caller still has to prove how readiness is reached. -/
theorem ready_certificate {g : Geometry rows cols} {s : State rows cols}
    (holds : Holds g .black s.board) (r : ReadyRegion g s.board) (komi2 : Int)
    (enough : 2 * (rows * cols : Nat) + komi2 <
      4 * ((g.securePoints ∪ r.config.region).card : Int))
    (playing : s.phase = .playing) (valid : s.board.HasLiberties)
    (protection : s.territoryProtected .black (g.territory ∪ r.config.region))
    (passes : s.consecutivePasses ≤ 1) (continues : s.staticContinuesFor .black) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  have coverage : g.securePoints ∪ r.config.region ⊆ (promote holds r).securePoints :=
    Finset.union_subset (old_secure_subset holds r) (region_secure holds r)
  have card := Finset.card_le_card coverage
  have sufficient : AreaSufficient (promote holds r) .black komi2 := by
    unfold AreaSufficient
    omega
  have history : s.territoryProtected .black (promote holds r).territory := by
    intro past member p inside occupied
    exact protection past member p (promoted_territory_subset holds r inside) occupied
  exact PureEyeFamily.certificate sufficient s playing (promoted_holds holds r)
    valid history passes continues

#print axioms connected_subset
#print axioms promoted_holds
#print axioms region_secure
#print axioms ready_certificate
end GoFormal.RegionPromotion
