import GoFormal.RegionCorrespondence
import GoFormal.RegionPromotion

/-! Interior Black chains in the local game are precisely confined global
chains when they have not reached an anchor. Capturing one must be covered by
the local failure convention before permanent-fill strategies can be composed. -/
namespace GoFormal.RegionInterior
open LocalRegion RegionCorrespondence
variable {rows cols : Nat}

theorem connected_closed {c : Config rows cols} {s : Position rows cols}
    {seed p : Point rows cols} (connected : seed ∈ c.connected s)
    (member : p ∈ chain s.fills seed) : p ∈ c.connected s := by
  obtain ⟨root, anchor, inside⟩ := Finset.mem_biUnion.mp connected
  let mask : Board rows cols := fun q => if q ∈ s.fills then some .black else none
  have same : chain s.fills seed = chain s.fills root := mask.component_eq_of_mem inside
  exact Finset.mem_biUnion.mpr ⟨root, anchor, same ▸ member⟩

theorem unconnected_chain {c : Config rows cols} {s : Position rows cols}
    {seed p : Point rows cols} (unconnected : seed ∉ c.connected s)
    (member : p ∈ chain s.fills seed) : p ∉ c.connected s := by
  intro connected
  let mask : Board rows cols := fun q => if q ∈ s.fills then some .black else none
  have reverse : seed ∈ chain s.fills p :=
    (mask.mem_component_iff p seed).mpr ((mask.mem_component_iff seed p).mp member).symm
  exact unconnected (connected_closed connected reverse)

theorem unconnected_avoids_anchors {c : Config rows cols} {s : Position rows cols}
    {seed p : Point rows cols} (occupied : seed ∈ s.fills)
    (unconnected : seed ∉ c.connected s) (member : p ∈ chain s.fills seed) :
    p ∉ c.anchors := by
  intro anchor
  let mask : Board rows cols := fun q => if q ∈ s.fills then some .black else none
  have root : mask seed = some .black := by simp [mask, occupied]
  have color : mask p = some .black := (mask.component_color member).symm.trans root
  have fill : p ∈ s.fills := by
    by_contra absent
    simp [mask, absent] at color
  have connected : p ∈ c.connected s := Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_inter.mpr ⟨fill, anchor⟩, mask.root_mem_flood p _⟩
  exact unconnected_chain unconnected member connected

/-- Removing wall-connected fills from the mask does not split any remaining
interior chain: connectivity to an anchor is a whole-chain property. -/
theorem interior_chain_eq {c : Config rows cols} {s : Position rows cols}
    {seed : Point rows cols} (occupied : seed ∈ s.fills)
    (unconnected : seed ∉ c.connected s) :
    chain (s.fills \ c.connected s) seed = chain s.fills seed := by
  let full : Board rows cols := fun p => if p ∈ s.fills then some .black else none
  let interior : Board rows cols := fun p => if p ∈ s.fills \ c.connected s then some .black else none
  have rootFull : full seed = some .black := by simp [full, occupied]
  have rootInterior : interior seed = some .black := by simp [interior, occupied, unconnected]
  apply Finset.Subset.antisymm
  · apply Board.component_subset_of_component_retained (color := .black)
    intro p member
    have color : interior p = some .black := (interior.component_color member).symm.trans rootInterior
    have fill : p ∈ s.fills \ c.connected s := by
      by_contra absent
      simp only [interior, ite_eq_right absent, reduceCtorEq] at color
    simp [(Finset.mem_sdiff.mp fill).1]
  · apply Board.component_subset_of_component_retained (color := .black)
    intro p member
    have color : full p = some .black := (full.component_color member).symm.trans rootFull
    have fill : p ∈ s.fills := by
      by_contra absent
      simp [full, absent] at color
    have notConnected := unconnected_chain unconnected member
    simp [fill, notConnected]

/-- No actual Black path can escape through the enclosing wall without first
reaching an anchor. Thus an unconnected local chain is the actual global chain. -/
theorem global_interior_chain_eq {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b)
    (anchors : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → p ∈ c.anchors)
    {seed : Point rows cols} (occupied : seed ∈ s.fills)
    (unconnected : seed ∉ c.connected s) :
    b.component seed = chain (s.fills \ c.connected s) seed := by
  rw [interior_chain_eq occupied unconnected]
  let mask : Board rows cols := fun p => if p ∈ s.fills then some .black else none
  have root : mask seed = some .black := by simp [mask, occupied]
  have fill_of_member {p : Point rows cols} (member : p ∈ chain s.fills seed) : p ∈ s.fills := by
    have color : mask p = some .black := (mask.component_color member).symm.trans root
    by_contra absent
    simp [mask, absent] at color
  apply Finset.Subset.antisymm
  · apply Board.component_subset_of_closed
    · exact mask.root_mem_flood seed _
    · intro p member q edge
      have fill := fill_of_member member
      have inside := related.valid.2.1 fill
      have black : b p = some .black := (related.black p inside).mpr fill
      have qBlack : b q = some .black := edge.2.symm.trans black
      by_cases qInside : q ∈ c.region
      · have qFill := (related.black q qInside).mp qBlack
        apply mask.component_closed member
        exact ⟨edge.1, by simp [mask, fill, qFill]⟩
      · exact False.elim (unconnected_avoids_anchors occupied unconnected member
          (anchors p inside q edge.1 qInside))
  · apply Board.component_subset_of_component_retained (color := .black)
    intro p member
    have fill := fill_of_member member
    exact (related.black p (related.valid.2.1 fill)).mpr fill

theorem global_interior_liberties_eq {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b)
    (anchors : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → p ∈ c.anchors)
    {seed : Point rows cols} (occupied : seed ∈ s.fills)
    (unconnected : seed ∉ c.connected s) :
    b.liberties (b.component seed) =
      liberties (chain (s.fills \ c.connected s) seed) (c.empty s) := by
  have same := global_interior_chain_eq related anchors occupied unconnected
  have confined : b.component seed ⊆ c.region := by
    rw [same, interior_chain_eq occupied unconnected]
    let mask : Board rows cols := fun p => if p ∈ s.fills then some .black else none
    have root : mask seed = some .black := by simp [mask, occupied]
    intro p member
    have color : mask p = some .black := (mask.component_color member).symm.trans root
    have fill : p ∈ s.fills := by
      by_contra absent
      simp [mask, absent] at color
    exact related.valid.2.1 fill
  rw [same]
  apply Finset.ext
  intro p
  simp only [Board.liberties, LocalRegion.liberties, adjacentTo, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_biUnion, Board.neighbors]
  constructor
  · rintro ⟨vacant, q, member, adjacent⟩
    have qInside : q ∈ c.region := by rw [←same] at member; exact confined member
    have inside : p ∈ c.region := by
      by_contra outside
      have black := related.boundary q qInside p adjacent outside
      rw [vacant] at black
      cases black
    exact ⟨(empty_iff related inside).mp vacant, q, member, adjacent⟩
  · rintro ⟨empty, q, member, adjacent⟩
    exact ⟨(empty_iff related (Finset.mem_sdiff.mp empty).1).mpr empty, q, member, adjacent⟩

/-- An actual capture of an interior Black fill is present in the local
capture set. Use on the intermediate board after a White placement. -/
theorem actual_interior_capture_local {c : Config rows cols} {s : Position rows cols}
    {b : Board rows cols} (related : Related c s b)
    (anchors : ∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → p ∈ c.anchors)
    {seed played : Point rows cols} (occupied : seed ∈ s.fills)
    (unconnected : seed ∉ c.connected s) (removed : seed ∈ b.capturedBy .white played) :
    seed ∈ captured played (s.fills \ c.connected s) (c.empty s) := by
  obtain ⟨q, near, member⟩ := Finset.mem_biUnion.mp removed
  split at member
  · rename_i condition
    have same := b.component_eq_of_mem member
    have qMember : q ∈ b.component seed := by rw [same]; exact b.root_mem_flood q _
    have exactChain := global_interior_chain_eq related anchors occupied unconnected
    rw [exactChain, interior_chain_eq occupied unconnected] at qMember
    let mask : Board rows cols := fun p => if p ∈ s.fills then some .black else none
    have root : mask seed = some .black := by simp [mask, occupied]
    have color : mask q = some .black := (mask.component_color qMember).symm.trans root
    have fill : q ∈ s.fills := by
      by_contra absent
      simp [mask, absent] at color
    have notConnected := unconnected_chain unconnected qMember
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_inter.mpr
      ⟨near, Finset.mem_sdiff.mpr ⟨fill, notConnected⟩⟩, ?_⟩
    have noLib : liberties (chain (s.fills \ c.connected s) q) (c.empty s) = ∅ := by
      rw [←global_interior_liberties_eq related anchors fill notConnected]
      exact condition.2
    rw [ite_eq_left noLib, ←global_interior_chain_eq related anchors fill notConnected]
    exact member
  · simp at member

theorem certificate_not_failed {c : Config rows cols} {s : Position rows cols} {n : Nat}
    (certificate : c.spec.Certificate .black (fun result => result = true) s n) :
    s.failed = false := by
  by_contra notFalse
  have failed : s.failed = true := by cases value : s.failed <;> simp_all
  have terminal : c.spec.Terminal s := by simp [Config.stopped, failed]
  have result : c.spec.ResultAt s false := by simp [Config.stopped, failed]
  have impossible := (certificate.at_terminal c.spec .black _ terminal).2 false result
  cases impossible

private theorem opponent_continuation {game : GameSpec} {owner : Color}
    {goal : game.Result → Prop} {s t : game.State} {n : Nat} {m : game.Action}
    (certificate : game.Certificate owner goal s n)
    (opponent : game.controller s ≠ .player owner) (step : game.Step s m t) :
    ∃ k, Nonempty (game.Certificate owner goal t k) := by
  cases certificate with
  | stop terminal _ _ => exact False.elim (game.terminal_no_step terminal step)
  | choose controller _ _ _ => exact False.elim (opponent controller)
  | respond _ _ next => exact ⟨_, ⟨next m t step⟩⟩

/-- Universal White coverage in a successful local certificate excludes the
conservative capture-failure branch. This is stronger than monotone fill counts. -/
theorem certificate_white_step_not_failed {c : Config rows cols}
    {s t : Position rows cols} {n : Nat} {m : Action rows cols}
    (certificate : c.spec.Certificate .black (fun result => result = true) s n)
    (white : s.toMove = .white) (step : c.play? s m = some t) : t.failed = false := by
  have opponent : c.spec.controller s ≠ .player .black := by simp [white]
  obtain ⟨_, ⟨child⟩⟩ := opponent_continuation certificate opponent step
  exact certificate_not_failed child

#print axioms interior_chain_eq
#print axioms global_interior_chain_eq
#print axioms global_interior_liberties_eq
#print axioms actual_interior_capture_local
#print axioms certificate_white_step_not_failed
end GoFormal.RegionInterior
