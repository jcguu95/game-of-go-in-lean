import GoFormal.RegionOutside

/-! Physical invariants for a finite collection of checked local strategies.
The collection retains exact masks and real histories; its region certificates
are not assumed to be executable global strategies. -/
namespace GoFormal.RegionWorld
open PureEyeFamily LocalRegion RegionCorrespondence RegionPromotion RegionWhiteBridge
variable {rows cols count : Nat}

structure Pack (c : Config rows cols) where
  position : Position rows cols
  budget : Nat
  certificate : c.spec.Certificate .black (fun result => result = true) position budget

def footprints (configs : Fin count → Config rows cols) (active : Finset (Fin count)) :=
  active.biUnion fun i => (configs i).region

def territory (g : Geometry rows cols) (configs : Fin count → Config rows cols)
    (active : Finset (Fin count)) := g.territory ∪ footprints configs active

def covered (g : Geometry rows cols) (configs : Fin count → Config rows cols)
    (active : Finset (Fin count)) := g.securePoints ∪ footprints configs active

structure World (g : Geometry rows cols) (configs : Fin count → Config rows cols)
    (active : Finset (Fin count)) (packs : ∀ i, Pack (configs i)) (komi2 : Int)
    (s : State rows cols) : Prop where
  playing : s.phase = .playing
  valid : s.board.HasLiberties
  holds : Holds g .black s.board
  related : ∀ i ∈ active, Related (configs i) (packs i).position s.board
  enclosure : ∀ i ∈ active, Enclosure g (configs i) s.board
  separate : ∀ i ∈ active, Disjoint (configs i).region g.territory
  disjoint : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
    Disjoint (configs i).region (configs j).region
  protection : s.territoryProtected .black (territory g configs active)
  passes : s.consecutivePasses ≤ 1
  continues : s.staticContinuesFor .black
  enough : 2 * (rows * cols : Nat) + komi2 < 4 * ((covered g configs active).card : Int)

def WhiteTurn (configs : Fin count → Config rows cols) (active : Finset (Fin count))
    (packs : ∀ i, Pack (configs i)) : Prop :=
  ∀ i ∈ active, (packs i).position.toMove = .white

def replace (configs : Fin count → Config rows cols) (packs : ∀ i, Pack (configs i))
    (i : Fin count) (next : Pack (configs i)) : ∀ j, Pack (configs j) :=
  fun j => if same : j = i then same.symm ▸ next else packs j

@[simp] theorem replace_same (configs : Fin count → Config rows cols)
    (packs : ∀ i, Pack (configs i)) (i : Fin count) (next : Pack (configs i)) :
    replace configs packs i next i = next := by simp [replace]

theorem replace_other (configs : Fin count → Config rows cols)
    (packs : ∀ i, Pack (configs i)) (i j : Fin count) (next : Pack (configs i))
    (different : j ≠ i) : replace configs packs i next j = packs j := by
  simp [replace, different]

theorem active_card_le (active : Finset (Fin count)) : active.card ≤ count := by
  simpa using Finset.card_le_univ active

theorem footprint_mem {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {i : Fin count} (chosen : i ∈ active)
    {p : Point rows cols} (inside : p ∈ (configs i).region) : p ∈ footprints configs active :=
  Finset.mem_biUnion.mpr ⟨i, chosen, inside⟩

theorem protection_region {g : Geometry rows cols}
    {configs : Fin count → Config rows cols} {active : Finset (Fin count)}
    {packs : ∀ i, Pack (configs i)} {komi2 : Int} {s : State rows cols}
    (world : World g configs active packs komi2 s) {i : Fin count} (chosen : i ∈ active) :
    s.territoryProtected .black (configs i).region := by
  intro past member p inside occupied
  exact world.protection past member p
    (Finset.mem_union_right _ (footprint_mem chosen inside)) occupied

theorem ready_of_stopped {c : Config rows cols} (pack : Pack c)
    (stopped : c.stopped pack.position = true) : c.ready pack.position := by
  have notFailed := RegionInterior.certificate_not_failed pack.certificate
  simpa [Config.stopped, notFailed] using stopped

def readyRegion {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s : State rows cols} (world : World g configs active packs komi2 s)
    (i : Fin count) (chosen : i ∈ active)
    (stopped : (configs i).stopped (packs i).position = true) : ReadyRegion g s.board where
  config := configs i
  position := (packs i).position
  ready := ready_of_stopped (packs i) stopped
  fills := fun p member => ((world.related i chosen).black p
    ((world.related i chosen).valid.2.1 member)).mpr member
  spaces := by
    intro p inside notFill
    have ready := ready_of_stopped (packs i) stopped
    apply (empty_iff (world.related i chosen) inside).mpr
    simpa [Config.empty, ready.1] using Finset.mem_sdiff.mpr ⟨inside, notFill⟩
  anchors := (world.enclosure i chosen).anchors
  boundary := (world.enclosure i chosen).boundary
  separate := world.separate i chosen

theorem enclosure_promoted {g : Geometry rows cols} {b : Board rows cols}
    {c : Config rows cols} (holds : Holds g .black b) (r : ReadyRegion g b)
    (enclosure : Enclosure g c b) : Enclosure (promote holds r) c b := by
  refine ⟨promoted_holds holds r, ?_, ?_, enclosure.complete⟩
  · intro p inside q adjacent outside
    exact wall_subset holds (enclosure.boundary p inside q adjacent outside)
  · intro p anchor
    obtain ⟨q, member, adjacent⟩ := enclosure.anchors p anchor
    exact ⟨q, wall_subset holds member, adjacent⟩

/-- Promoting one ready region shrinks the unfinished collection while
preserving actual history protection and increasing guaranteed covered area. -/
theorem promote_world {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s : State rows cols} (world : World g configs active packs komi2 s)
    (i : Fin count) (chosen : i ∈ active)
    (stopped : (configs i).stopped (packs i).position = true) :
    World (promote world.holds (readyRegion world i chosen stopped)) configs
      (active.erase i) packs komi2 s := by
  let r := readyRegion world i chosen stopped
  have remaining : footprints configs (active.erase i) ⊆ footprints configs active := by
    intro p member
    obtain ⟨j, activeJ, inside⟩ := Finset.mem_biUnion.mp member
    exact footprint_mem (Finset.mem_erase.mp activeJ).2 inside
  have newHistory : territory (promote world.holds r) configs (active.erase i) ⊆
      territory g configs active := by
    intro p member
    rcases Finset.mem_union.mp member with promoted | unfinished
    · rcases Finset.mem_union.mp (promoted_territory_subset world.holds r promoted) with old | inside
      · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ (footprint_mem chosen inside)
    · exact Finset.mem_union_right _ (remaining unfinished)
  have newCovered : covered g configs active ⊆
      covered (promote world.holds r) configs (active.erase i) := by
    intro p member
    rcases Finset.mem_union.mp member with old | unfinished
    · exact Finset.mem_union_left _ (old_secure_subset world.holds r old)
    · obtain ⟨j, activeJ, inside⟩ := Finset.mem_biUnion.mp unfinished
      by_cases same : j = i
      · subst j
        exact Finset.mem_union_left _ (region_secure world.holds r inside)
      · exact Finset.mem_union_right _ (footprint_mem (Finset.mem_erase.mpr ⟨same, activeJ⟩) inside)
  refine ⟨world.playing, world.valid, promoted_holds world.holds r, ?_, ?_, ?_, ?_, ?_,
    world.passes, world.continues, ?_⟩
  · intro j activeJ
    exact world.related j (Finset.mem_erase.mp activeJ).2
  · intro j activeJ
    exact enclosure_promoted world.holds r (world.enclosure j (Finset.mem_erase.mp activeJ).2)
  · intro j activeJ
    apply Finset.disjoint_left.mpr
    intro p inside inTerritory
    rcases Finset.mem_union.mp (promoted_territory_subset world.holds r inTerritory) with old | region
    · exact Finset.disjoint_left.mp (world.separate j (Finset.mem_erase.mp activeJ).2) inside old
    · exact Finset.disjoint_left.mp (world.disjoint j (Finset.mem_erase.mp activeJ).2 i chosen
        (Finset.mem_erase.mp activeJ).1) inside region
  · intro j activeJ k activeK different
    exact world.disjoint j (Finset.mem_erase.mp activeJ).2 k (Finset.mem_erase.mp activeK).2 different
  · intro past member p inside occupied
    exact world.protection past member p (newHistory inside) occupied
  · have bound := Finset.card_le_card newCovered
    have enough := world.enough
    change 2 * (rows * cols : Nat) + komi2 <
      4 * ((covered (promote world.holds r) configs (active.erase i)).card : Int)
    omega

theorem white_after_promotion {configs : Fin count → Config rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)}
    (white : WhiteTurn configs active packs) (i : Fin count) :
    WhiteTurn configs (active.erase i) packs :=
  fun j member => white j (Finset.mem_erase.mp member).2

/-- Once the active collection is empty, the existing complete pure-eye
strategy supplies genuine global scoring, including later intruders. -/
theorem empty_certificate {g : Geometry rows cols} {configs : Fin count → Config rows cols}
    {packs : ∀ i, Pack (configs i)} {komi2 : Int} {s : State rows cols}
    (world : World g configs ∅ packs komi2 s) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  have enough : AreaSufficient g .black komi2 := by
    simpa [AreaSufficient, covered, footprints] using world.enough
  have history : s.territoryProtected .black g.territory := by
    simpa [territory, footprints] using world.protection
  exact PureEyeFamily.certificate enough s world.playing world.holds world.valid history
    world.passes world.continues

#print axioms promote_world
#print axioms empty_certificate
end GoFormal.RegionWorld
