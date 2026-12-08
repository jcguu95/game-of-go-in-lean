import GoFormal.RegionComposition
import GoFormal.PureEyeLeaf
import GoFormal.DagChecker

/-! Untrusted finite static-leaf witnesses. Native solver answers are not
inputs: each local DAG is independently checked for complete White coverage. -/
namespace GoFormal.RegionLeaf
open PureEyeFamily LocalRegion RegionCorrespondence RegionWhiteBridge RegionWorld
variable {rows cols : Nat}

structure RegionWitness (rows cols : Nat) where
  config : Config rows cols
  position : Position rows cols
  nodes : Array (GameSpec.DagNode (Action rows cols))
  root : Nat

structure Witness (rows cols : Nat) where
  pure : PureEyeLeaf.Witness rows cols
  regions : Array (RegionWitness rows cols)

def Witness.configs (w : Witness rows cols) (i : Fin w.regions.size) : Config rows cols :=
  w.regions[i].config

instance {c : Config rows cols} {position : Position rows cols} {b : Board rows cols} :
    Decidable (Related c position b) := by
  let predicate : Prop := c.valid position ∧
      (∀ p ∈ c.region, b p = some .white ↔ p ∈ position.white) ∧
      (∀ p ∈ c.region, b p = some .black ↔ p ∈ position.fills) ∧
      (∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → b q = some .black)
  haveI : Decidable (c.valid position) := inferInstance
  haveI : Decidable (∀ p ∈ c.region, b p = some Color.white ↔ p ∈ position.white) := inferInstance
  haveI : Decidable (∀ p ∈ c.region, b p = some Color.black ↔ p ∈ position.fills) := inferInstance
  haveI : Decidable (∀ p ∈ c.region, ∀ q,
    Adjacent p q → q ∉ c.region → b q = some Color.black) := inferInstance
  haveI : Decidable predicate := by dsimp only [predicate]; infer_instance
  exact decidable_of_iff predicate
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.valid, h.white, h.black, h.boundary⟩⟩

instance {g : Geometry rows cols} {c : Config rows cols} {b : Board rows cols} :
    Decidable (Enclosure g c b) := by
  let predicate : Prop := Holds g .black b ∧
      (∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → q ∈ g.wall) ∧
      (∀ p ∈ c.anchors, ∃ q ∈ g.wall, Adjacent p q) ∧
      (∀ p ∈ c.region, ∀ q, Adjacent p q → q ∉ c.region → p ∈ c.anchors)
  haveI : Decidable (Holds g Color.black b) := inferInstance
  haveI : Decidable (∀ p ∈ c.region, ∀ q,
    Adjacent p q → q ∉ c.region → q ∈ g.wall) := inferInstance
  haveI : Decidable (∀ p ∈ c.anchors, ∃ q ∈ g.wall, Adjacent p q) := inferInstance
  haveI : Decidable (∀ p ∈ c.region, ∀ q,
    Adjacent p q → q ∉ c.region → p ∈ c.anchors) := inferInstance
  haveI : Decidable predicate := by dsimp only [predicate]; infer_instance
  exact decidable_of_iff predicate
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.holds, h.boundary, h.anchors, h.complete⟩⟩

def Conditions (w : Witness rows cols) (g : Geometry rows cols) (komi2 : Int)
    (s : State rows cols) : Prop :=
  s.phase = .playing ∧ s.board.HasLiberties ∧ Holds g .black s.board ∧
  (∀ i : Fin w.regions.size, Related (w.configs i) w.regions[i].position s.board) ∧
  (∀ i : Fin w.regions.size, Enclosure g (w.configs i) s.board) ∧
  (∀ i : Fin w.regions.size, Disjoint (w.configs i).region g.territory) ∧
  (∀ i j : Fin w.regions.size, i ≠ j → Disjoint (w.configs i).region (w.configs j).region) ∧
  s.territoryProtected .black (territory g w.configs Finset.univ) ∧
  s.consecutivePasses ≤ 1 ∧ s.staticContinuesFor .black ∧
  (2 * (rows * cols : Nat) + komi2 < 4 * ((covered g w.configs Finset.univ).card : Int)) ∧
  (∀ i : Fin w.regions.size, w.regions[i].position.toMove = .white)

instance (w : Witness rows cols) (g : Geometry rows cols) (komi2 : Int) (s : State rows cols) :
    Decidable (Conditions w g komi2 s) := by unfold Conditions; infer_instance

def Witness.localChecks (w : Witness rows cols) : Bool :=
  (List.ofFn (fun i : Fin w.regions.size => i)).all fun i =>
    GameSpec.DagChecker.verify (w.configs i).backend .black (fun result => result = true)
      w.regions[i].nodes w.regions[i].position w.regions[i].root

def check (w : Witness rows cols) (komi2 : Int) (s : State rows cols) : Bool :=
  if valid : w.pure.Valid then
    decide (Conditions w (w.pure.geometry valid) komi2 s) && w.localChecks
  else false

theorem check_eq_true (w : Witness rows cols) (komi2 : Int) (s : State rows cols)
    (valid : w.pure.Valid) (conditions : Conditions w (w.pure.geometry valid) komi2 s)
    (localChecks : w.localChecks = true) : check w komi2 s = true := by
  simp [check, valid, conditions, localChecks]

theorem check_eq_false_of_conditions (w : Witness rows cols) (komi2 : Int) (s : State rows cols)
    (valid : w.pure.Valid) (bad : ¬Conditions w (w.pure.geometry valid) komi2 s) :
    check w komi2 s = false := by
  simp [check, valid, bad]

theorem check_eq_false_of_local (w : Witness rows cols) (komi2 : Int) (s : State rows cols)
    (bad : w.localChecks = false) : check w komi2 s = false := by
  simp [check, bad]

/-- Accepted data yields the full actual Go strategy. No native Boolean life
label, hash equality, local terminal score, or simulation axiom is trusted. -/
theorem check_sound (w : Witness rows cols) (komi2 : Int) (s : State rows cols)
    (checked : check w komi2 s = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  classical
  unfold check at checked
  split at checked
  · rename_i pureValid
    obtain ⟨conditions, localChecks⟩ :
        decide (Conditions w (w.pure.geometry pureValid) komi2 s) = true ∧ w.localChecks = true := by
      simpa only [Bool.and_eq_true] using checked
    obtain ⟨playing, valid, holds, related, enclosure, separate, disjoint, protection,
      passes, continues, enough, white⟩ := of_decide_eq_true conditions
    have localChecked : ∀ i : Fin w.regions.size,
        GameSpec.DagChecker.verify (w.configs i).backend .black (fun result => result = true)
          w.regions[i].nodes w.regions[i].position w.regions[i].root = true := by
      simpa [Witness.localChecks, List.all_eq_true, List.mem_ofFn] using localChecks
    let packs : ∀ i, Pack (w.configs i) := fun i =>
      ⟨w.regions[i].position, w.regions[i].nodes.size,
        Classical.choice (GameSpec.DagChecker.verify_sound (w.configs i).backend .black _
          w.regions[i].nodes w.regions[i].position w.regions[i].root (localChecked i))⟩
    have world : World (w.pure.geometry pureValid) w.configs Finset.univ packs komi2 s :=
      ⟨playing, valid, holds, fun i _ => related i, fun i _ => enclosure i,
        fun i _ => separate i, fun i _ j _ different => disjoint i j different,
        protection, passes, continues, enough⟩
    exact RegionComposition.certificate world (fun i _ => white i)
  · cases checked

/-- Local certificates may also be supplied as previously checked theorems.
Their budgets belong to the local strategies; the raw program pool is not
needed to reconstruct those already proved strategies. -/
def Witness.LocalStrategies (w : Witness rows cols) : Prop :=
  ∀ i : Fin w.regions.size, ∃ budget,
    Nonempty ((w.configs i).spec.Certificate .black (fun result => result = true)
      w.regions[i].position budget)

theorem conditions_sound (w : Witness rows cols) (komi2 : Int) (s : State rows cols)
    (pureValid : w.pure.Valid)
    (conditions : Conditions w (w.pure.geometry pureValid) komi2 s)
    (localStrategies : w.LocalStrategies) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  classical
  obtain ⟨playing, valid, holds, related, enclosure, separate, disjoint, protection,
    passes, continues, enough, white⟩ := conditions
  let packs : ∀ i, Pack (w.configs i) := fun i =>
    ⟨w.regions[i].position, Classical.choose (localStrategies i),
      Classical.choice (Classical.choose_spec (localStrategies i))⟩
  have world : World (w.pure.geometry pureValid) w.configs Finset.univ packs komi2 s :=
    ⟨playing, valid, holds, fun i _ => related i, fun i _ => enclosure i,
      fun i _ => separate i, fun i _ j _ different => disjoint i j different,
      protection, passes, continues, enough⟩
  exact RegionComposition.certificate world (fun i _ => white i)

#print axioms check_sound
#print axioms conditions_sound
end GoFormal.RegionLeaf
