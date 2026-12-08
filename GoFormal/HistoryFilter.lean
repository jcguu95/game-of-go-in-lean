import GoFormal.SankoFrame

/-! Conservative history filters for shared certificate nodes. The hash is an
arbitrary function, never an equality oracle. Selected target membership and
filter inclusion are proof obligations; hash collisions may only reject data. -/
namespace GoFormal.HistoryFilter
variable {rows cols : Nat}

def requiredCovered (parent child : List (Board rows cols))
    (before after : Board rows cols) : Bool :=
  child.all fun board => decide (board ∈ parent ∨ board = before ∨ board = after)

theorem requiredCovered_correct (parent child : List (Board rows cols))
    (before after : Board rows cols) : requiredCovered parent child before after = true ↔
    ∀ board ∈ child, board ∈ parent ∨ board = before ∨ board = after := by
  simp [requiredCovered, List.all_eq_true]

structure Summary (rows cols : Nat) where
  words : Fin 4 → Nat
  commonBlack : Finset (Point rows cols)
  commonWhite : Finset (Point rows cols)
  minStones : Nat
  territory : Finset (Point rows cols)

def bucket (hash : Board rows cols → Nat) (board : Board rows cols) (lane : Fin 4) : Fin 64 :=
  ⟨(hash board >>> (16 * lane.val)) % 64, Nat.mod_lt _ (by decide)⟩

def WordIncludes (parent child : Nat) : Prop :=
  ∀ bit : Fin 64, Nat.testBit child bit.val = true → Nat.testBit parent bit.val = true

instance (parent child : Nat) : Decidable (WordIncludes parent child) := by
  unfold WordIncludes
  infer_instance

def Summary.Dominates (parent child : Summary rows cols) : Prop :=
  parent.minStones ≤ child.minStones ∧ parent.commonBlack ⊆ child.commonBlack ∧
  parent.commonWhite ⊆ child.commonWhite ∧
  ∀ lane, WordIncludes (parent.words lane) (child.words lane)

instance (parent child : Summary rows cols) : Decidable (parent.Dominates child) := by
  unfold Summary.Dominates
  infer_instance

def Summary.MayProduce (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (board : Board rows cols) : Prop :=
  summary.minStones ≤ (board.stones .black).card + (board.stones .white).card ∧
  (∀ p ∈ summary.commonBlack, board p = some .black) ∧
  (∀ p ∈ summary.commonWhite, board p = some .white) ∧
  ∀ lane, Nat.testBit (summary.words lane) (bucket hash board lane).val = true

instance (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (board : Board rows cols) : Decidable (summary.MayProduce hash board) := by
  unfold Summary.MayProduce
  infer_instance

def Summary.Allowed (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (current : Board rows cols) (past : Board rows cols) : Prop :=
  ¬summary.MayProduce hash past ∧
  ∀ p ∈ summary.territory, past p = some .black → current p = some .black

instance (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (current past : Board rows cols) : Decidable (summary.Allowed hash current past) := by
  unfold Summary.Allowed
  infer_instance

theorem mayProduce_of_dominates {parent child : Summary rows cols}
    {hash : Board rows cols → Nat} {board : Board rows cols}
    (dominates : parent.Dominates child) (member : child.MayProduce hash board) :
    parent.MayProduce hash board := by
  obtain ⟨minimum, black, white, words⟩ := dominates
  obtain ⟨stones, commonBlack, commonWhite, present⟩ := member
  exact ⟨minimum.trans stones, fun p inside => commonBlack p (black inside),
    fun p inside => commonWhite p (white inside),
    fun lane => words lane (bucket hash board lane) (present lane)⟩

/-- This is a finite per-edge obligation on the actual source/target boards.
Only Black stones in the child's protected territory must be retained. -/
def EdgeCompatible (parent child : Summary rows cols)
    (before after : Board rows cols) : Prop :=
  parent.Dominates child ∧ child.territory ⊆ parent.territory ∧
  ∀ p ∈ child.territory, before p = some .black → after p = some .black

instance (parent child : Summary rows cols) (before after : Board rows cols) :
    Decidable (EdgeCompatible parent child before after) := by
  unfold EdgeCompatible
  infer_instance

theorem allowed_extension {parent child : Summary rows cols}
    {hash : Board rows cols → Nat} {before after : Board rows cols}
    (edge : EdgeCompatible parent child before after) :
    ∀ past, parent.Allowed hash before past → child.Allowed hash after past := by
  obtain ⟨dominates, territory, retained⟩ := edge
  intro past allowed
  exact ⟨fun present => allowed.1 (mayProduce_of_dominates dominates present),
    fun p inside occupied => retained p inside (allowed.2 p (territory inside) occupied)⟩

theorem target_excluded {summary : Summary rows cols} {hash : Board rows cols → Nat}
    {current target : Board rows cols} (present : summary.MayProduce hash target) :
    ¬summary.Allowed hash current target := fun allowed => allowed.1 present

theorem protects_territory {summary : Summary rows cols} {hash : Board rows cols → Nat}
    {current : Board rows cols} {territory : Finset (Point rows cols)}
    (subset : territory ⊆ summary.territory) :
    ∀ past, summary.Allowed hash current past → ∀ p ∈ territory,
      past p = some .black → current p = some .black := by
  intro past allowed p inside occupied
  exact allowed.2 p (subset inside) occupied

#print axioms allowed_extension
#print axioms target_excluded
end GoFormal.HistoryFilter

namespace GoFormal.PureEyeLeaf
variable {rows cols : Nat}

theorem frame_family (w : Witness rows cols) (valid : w.Valid)
    (komi2 : Int) (f : SankoFrame.Frame rows cols) (template : State rows cols)
    (frameFacts : f.Matches template)
    (conditions : Conditions (w.geometry valid) .black komi2 template)
    (required : List (Board rows cols)) (allowed : Board rows cols → Prop)
    (protects : ∀ past, allowed past → ∀ p ∈ (w.geometry valid).territory,
      past p = some .black → f.board p = some .black) :
    SankoFrame.Family komi2 f required allowed := by
  intro s guard
  have sameBoard : s.board = template.board := guard.1.board.trans frameFacts.board.symm
  have sameTurn : s.toMove = template.toMove := guard.1.toMove.trans frameFacts.toMove.symm
  have samePasses : s.consecutivePasses = template.consecutivePasses :=
    guard.1.passes.trans frameFacts.passes.symm
  have protection := State.territory_protected_of_history_allows guard.2.allows
    (fun past permitted p inside occupied => by
      rw [guard.1.board]
      exact protects past permitted p inside occupied)
  have actual := conditions_same_frame conditions sameBoard sameTurn samePasses guard.1.playing protection
  exact check_sound w .black komi2 s (by simp [check, valid, actual])

#print axioms frame_family
end GoFormal.PureEyeLeaf
