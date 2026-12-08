import GoFormal.FastSankoFrame
import GoFormal.SankoValidFrame
import GoFormal.CheckedChunks

/-! A finite row checker for guarded Sanko root strategies.

The data contains exact frames, conservative history summaries, exact history
exceptions, and backward child references. Accepted rows imply actual guarded
strategy families, using the existing Sanko move/history theorems. Static cuts
enter through an explicitly required sound cut checker; an external winning
flag cannot discharge that parameter. This module does not certify a dataset.
-/
namespace GoFormal.SankoCheckedFrameRows
open SankoFrame HistoryFilter
variable {rows cols : Nat}

structure Description (rows cols : Nat) where
  frame : Frame rows cols
  summary : Summary rows cols
  required : List (Board rows cols)
  exceptions : List (Board rows cols)

def Description.allowed (d : Description rows cols) (hash : Board rows cols → Nat)
    (past : Board rows cols) : Prop :=
  d.summary.AllowedExcept hash d.frame.board d.exceptions past

instance (d : Description rows cols) (hash : Board rows cols → Nat)
    (past : Board rows cols) : Decidable (d.allowed hash past) := by
  unfold Description.allowed
  infer_instance

def Description.guard (d : Description rows cols) (hash : Board rows cols → Nat)
    (s : State rows cols) : Prop :=
  SankoValidFrame.Guard d.frame d.required (d.allowed hash) s

abbrev Description.Family (d : Description rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) : Prop :=
  SankoValidFrame.Family threshold d.frame d.required (d.allowed hash)

inductive Recipe (rows cols : Nat) where
  | cut (key : Nat)
  | chooseStone (point : Point rows cols) (child : Nat)
  | choosePass (child : Option Nat)
  | respond (passChild : Option Nat) (placements : Point rows cols → Option Nat)
      (resignationCovered : Bool)

structure Row (rows cols : Nat) where
  description : Description rows cols
  recipe : Recipe rows cols

abbrev Table (rows cols : Nat) := Nat → Option (Row rows cols)
abbrev CutChecker (rows cols : Nat) := Nat → Description rows cols → Bool

def EdgeCondition (hash : Board rows cols → Nat) (parent child : Description rows cols)
    (target : Frame rows cols) : Prop :=
  child.frame.board = target.board ∧ child.frame.toMove = target.toMove ∧
  child.frame.passes = target.passes ∧
  EdgeCompatible parent.summary child.summary parent.frame.board child.frame.board ∧
  exceptionsCovered parent.exceptions child.summary hash child.frame.board child.exceptions = true ∧
  requiredCovered parent.required child.required parent.frame.board child.frame.board = true ∧
  child.allowed hash child.frame.board

instance (hash : Board rows cols → Nat) (parent child : Description rows cols)
    (target : Frame rows cols) : Decidable (EdgeCondition hash parent child target) := by
  unfold EdgeCondition
  infer_instance

structure EdgeFacts (hash : Board rows cols → Nat) (parent child : Description rows cols)
    (target : Frame rows cols) : Prop where
  sameFrame : child.frame = target
  coverage : ∀ past ∈ child.required,
    past ∈ parent.required ∨ past = parent.frame.board ∨ past = target.board
  extension : ∀ past, parent.allowed hash past → child.allowed hash past
  newAllowed : child.allowed hash target.board

theorem edge_condition_sound {hash : Board rows cols → Nat}
    {parent child : Description rows cols} {target : Frame rows cols}
    (checked : EdgeCondition hash parent child target) : EdgeFacts hash parent child target := by
  obtain ⟨board, turn, passes, edge, exceptions, required, current⟩ := checked
  refine ⟨Frame.eq_of_fields board turn passes, ?_, ?_, ?_⟩
  · have coverage := (requiredCovered_correct _ _ _ _).mp required
    intro past member
    simpa only [board] using coverage past member
  · exact allowedExcept_extension edge ((exceptionsCovered_correct _ _ _ _ _).mp exceptions)
  · simpa only [board] using current

def ChildCondition (table : Table rows cols) (hash : Board rows cols → Nat)
    (index child : Nat) (parent : Description rows cols) (target : Frame rows cols) : Prop :=
  match table child with
  | none => False
  | some row => child < index ∧ EdgeCondition hash parent row.description target

instance (table : Table rows cols) (hash : Board rows cols → Nat)
    (index child : Nat) (parent : Description rows cols) (target : Frame rows cols) :
    Decidable (ChildCondition table hash index child parent target) := by
  unfold ChildCondition
  split <;> infer_instance

def PassCondition (table : Table rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) (index : Nat) (parent : Description rows cols)
    (child : Option Nat) : Prop :=
  match child with
  | none => parent.frame.passes = 1 ∧ threshold < margin2 Rules.sanko parent.frame.board {}
  | some child => parent.frame.passes + 1 < 2 ∧
      ChildCondition table hash index child parent parent.frame.afterPassFrame

instance (table : Table rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) (index : Nat) (parent : Description rows cols) (child : Option Nat) :
    Decidable (PassCondition table hash threshold index parent child) := by
  cases child <;> dsimp [PassCondition] <;> infer_instance

def PlacementCondition (table : Table rows cols) (hash : Board rows cols → Nat)
    (index : Nat) (parent : Description rows cols) (point : Point rows cols)
    (child : Option Nat) : Prop :=
  match child with
  | none => ¬parent.frame.FastStonePossible point ∨
      parent.frame.fastAfterStone point ∈ parent.required
  | some child => ChildCondition table hash index child parent (parent.frame.fastAfterStoneFrame point)

instance (table : Table rows cols) (hash : Board rows cols → Nat)
    (index : Nat) (parent : Description rows cols) (point : Point rows cols)
    (child : Option Nat) : Decidable (PlacementCondition table hash index parent point child) := by
  cases child <;> dsimp [PlacementCondition] <;> infer_instance

def RuleCondition (table : Table rows cols) (hash : Board rows cols → Nat)
    (cutCheck : CutChecker rows cols) (threshold : Int) (index : Nat)
    (parent : Description rows cols) (recipe : Recipe rows cols) : Prop :=
  match recipe with
  | .cut key => cutCheck key parent = true
  | .chooseStone point child => parent.frame.toMove = .black ∧
      parent.frame.FastStonePossible point ∧ ¬parent.allowed hash (parent.frame.fastAfterStone point) ∧
      ChildCondition table hash index child parent (parent.frame.fastAfterStoneFrame point)
  | .choosePass child => parent.frame.toMove = .black ∧
      PassCondition table hash threshold index parent child
  | .respond passChild placements resignationCovered => parent.frame.toMove = .white ∧
      resignationCovered = true ∧ PassCondition table hash threshold index parent passChild ∧
      ∀ point, PlacementCondition table hash index parent point (placements point)

instance (table : Table rows cols) (hash : Board rows cols → Nat)
    (cutCheck : CutChecker rows cols) (threshold : Int) (index : Nat)
    (parent : Description rows cols) (recipe : Recipe rows cols) :
    Decidable (RuleCondition table hash cutCheck threshold index parent recipe) := by
  cases recipe <;> dsimp [RuleCondition] <;> infer_instance

def checkRow (table : Table rows cols) (hash : Board rows cols → Nat)
    (cutCheck : CutChecker rows cols) (threshold : Int) (index : Nat) : Bool :=
  match table index with
  | none => false
  | some row => decide (row.description.allowed hash row.description.frame.board ∧
      RuleCondition table hash cutCheck threshold index row.description row.recipe)

def RowProperty (table : Table rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) (index : Nat) : Prop :=
  match table index with
  | none => False
  | some row => row.description.Family hash threshold

theorem child_condition_sound {table : Table rows cols} {hash : Board rows cols → Nat}
    {index child : Nat} {parent : Description rows cols} {target : Frame rows cols}
    (checked : ChildCondition table hash index child parent target) :
    ∃ row, table child = some row ∧ child < index ∧
      EdgeFacts hash parent row.description target := by
  cases lookup : table child with
  | none => simp [ChildCondition, lookup] at checked
  | some row =>
      have conditions : child < index ∧ EdgeCondition hash parent row.description target := by
        simpa only [ChildCondition, lookup] using checked
      exact ⟨row, rfl, conditions.1, edge_condition_sound conditions.2⟩

def earlierChild (table : Table rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) (index : Nat)
    (earlier : ∀ child, child < index → RowProperty table hash threshold child)
    (child : Fin index) : Child threshold rows cols :=
  ⟨(fun s => ∃ row, table child.val = some row ∧ row.description.guard hash s), by
    intro s ⟨row, lookup, guard⟩
    have family : row.description.Family hash threshold := by
      simpa only [RowProperty, lookup] using earlier child.val child.isLt
    exact family s guard⟩

def earlierChildren (table : Table rows cols) (hash : Board rows cols → Nat)
    (threshold : Int) (index : Nat)
    (earlier : ∀ child, child < index → RowProperty table hash threshold child) :
    List (Child threshold rows cols) :=
  terminalChild :: List.ofFn (earlierChild table hash threshold index earlier)

theorem earlier_child_guard {table : Table rows cols} {hash : Board rows cols → Nat}
    {threshold : Int} {index : Nat}
    {earlier : ∀ child, child < index → RowProperty table hash threshold child}
    {child : Fin index} {row : Row rows cols} (lookup : table child.val = some row) :
    (earlierChild table hash threshold index earlier child).guard = row.description.guard hash := by
  funext s
  simp [earlierChild, lookup]

theorem earlier_child_covered {table : Table rows cols} {hash : Board rows cols → Nat}
    {threshold : Int} {index : Nat}
    {earlier : ∀ child, child < index → RowProperty table hash threshold child}
    {child : Nat} {row : Row rows cols} {target : State rows cols}
    (lookup : table child = some row) (before : child < index)
    (guard : row.description.guard hash target) :
    Covered threshold (earlierChildren table hash threshold index earlier) target := by
  let j : Fin index := ⟨child, before⟩
  refine ⟨earlierChild table hash threshold index earlier j, ?_, ?_⟩
  · apply List.mem_cons_of_mem
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  · exact ⟨row, lookup, guard⟩

theorem edge_pass_coverage {hash : Board rows cols → Nat}
    {parent child : Description rows cols}
    (edge : EdgeFacts hash parent child parent.frame.afterPassFrame) :
    ∀ past ∈ child.required, past ∈ parent.required ∨ past = parent.frame.board := by
  intro past member
  rcases edge.coverage past member with old | source | target
  · exact Or.inl old
  · exact Or.inr source
  · exact Or.inr target

theorem rule_sound {table : Table rows cols} {hash : Board rows cols → Nat}
    {cutCheck : CutChecker rows cols} {threshold : Int} {index : Nat}
    {parent : Description rows cols} {recipe : Recipe rows cols}
    (cutSound : ∀ key description, cutCheck key description = true →
      description.Family hash threshold)
    (earlier : ∀ child, child < index → RowProperty table hash threshold child)
    (checked : RuleCondition table hash cutCheck threshold index parent recipe) :
    parent.Family hash threshold := by
  cases recipe with
  | cut key => exact cutSound key parent checked
  | chooseStone point child =>
      obtain ⟨black, possible, fresh, reference⟩ := checked
      obtain ⟨row, lookup, before, edgeFast⟩ := child_condition_sound reference
      have edge : EdgeFacts hash parent row.description (parent.frame.afterStoneFrame point) := by
        simpa only [Frame.fastAfterStoneFrame_eq] using edgeFast
      have childFamily : row.description.Family hash threshold := by
        simpa only [RowProperty, lookup] using earlier child before
      have continuation : SankoValidFrame.Family threshold (parent.frame.afterStoneFrame point)
          row.description.required (row.description.allowed hash) := by
        simpa only [Description.Family, edge.sameFrame] using childFamily
      exact SankoValidFrame.choose_stone black ((parent.frame.fastStonePossible_iff point).mp possible)
        (by simpa only [Frame.fastAfterStone_eq] using fresh)
        edge.coverage edge.extension edge.newAllowed continuation
  | choosePass child =>
      obtain ⟨black, passCondition⟩ := checked
      cases child with
      | none =>
          exact SankoValidFrame.choose_finishing_pass black passCondition.1 passCondition.2
      | some child =>
          obtain ⟨notFinished, reference⟩ := passCondition
          obtain ⟨row, lookup, before, edge⟩ := child_condition_sound reference
          have childFamily : row.description.Family hash threshold := by
            simpa only [RowProperty, lookup] using earlier child before
          have continuation : SankoValidFrame.Family threshold parent.frame.afterPassFrame
              row.description.required (row.description.allowed hash) := by
            simpa only [Description.Family, edge.sameFrame] using childFamily
          exact SankoValidFrame.choose_pass black notFinished (edge_pass_coverage edge)
            edge.extension edge.newAllowed continuation
  | respond passChild placements resignationCovered =>
      obtain ⟨white, _, passCondition, placementsCondition⟩ := checked
      apply SankoValidFrame.respond_white white (earlierChildren table hash threshold index earlier)
      · exact List.mem_cons_self
      · intro s guard t step
        cases passChild with
        | none =>
            exact ⟨terminalChild, List.mem_cons_self,
              pass_finished_terminal guard.1.1 passCondition.1 passCondition.2 step⟩
        | some child =>
            obtain ⟨notFinished, reference⟩ := passCondition
            obtain ⟨row, lookup, before, edge⟩ := child_condition_sound reference
            have canonical := SankoValidFrame.pass_child_guard guard notFinished step
              (edge_pass_coverage edge) edge.extension edge.newAllowed
            have actual : row.description.guard hash t := by
              simpa only [Description.guard, edge.sameFrame] using canonical
            exact earlier_child_covered lookup before actual
      · intro point s guard t step
        have placement := placementsCondition point
        cases selected : placements point with
        | none =>
            have excluded : ¬parent.frame.StonePossible point ∨
                parent.frame.afterStone point ∈ parent.required := by
              simpa only [PlacementCondition, selected, Frame.fastStonePossible_iff,
                Frame.fastAfterStone_eq] using placement
            rcases excluded with impossible | repeated
            · exact False.elim (impossible (stone_possible_of_step guard.1.1 step))
            · exact False.elim
                (stone_forbidden_of_seen guard.1.1 guard.1.2.seen repeated ⟨t, step⟩)
        | some child =>
            have reference : ChildCondition table hash index child parent
                (parent.frame.fastAfterStoneFrame point) := by
              simpa only [PlacementCondition, selected] using placement
            obtain ⟨row, lookup, before, edgeFast⟩ := child_condition_sound reference
            have edge : EdgeFacts hash parent row.description (parent.frame.afterStoneFrame point) := by
              simpa only [Frame.fastAfterStoneFrame_eq] using edgeFast
            have canonical := SankoValidFrame.stone_child_guard guard step edge.coverage
              edge.extension edge.newAllowed
            have actual : row.description.guard hash t := by
              simpa only [Description.guard, edge.sameFrame] using canonical
            exact earlier_child_covered lookup before actual

theorem row_sound {table : Table rows cols} {hash : Board rows cols → Nat}
    {cutCheck : CutChecker rows cols} {threshold : Int} {index : Nat}
    (cutSound : ∀ key description, cutCheck key description = true →
      description.Family hash threshold)
    (earlier : ∀ child, child < index → RowProperty table hash threshold child)
    (accepted : checkRow table hash cutCheck threshold index = true) :
    RowProperty table hash threshold index := by
  cases lookup : table index with
  | none => simp [checkRow, lookup] at accepted
  | some row =>
      have conditions : row.description.allowed hash row.description.frame.board ∧
          RuleCondition table hash cutCheck threshold index row.description row.recipe :=
        of_decide_eq_true (by simpa only [checkRow, lookup] using accepted)
      simpa only [RowProperty, lookup] using rule_sound cutSound earlier conditions.2

theorem family_of_prefix {table : Table rows cols} {hash : Board rows cols → Nat}
    {cutCheck : CutChecker rows cols} {threshold : Int} {count index : Nat} {row : Row rows cols}
    (cutSound : ∀ key description, cutCheck key description = true →
      description.Family hash threshold)
    (checked : CheckedChunks.PrefixAccepted (checkRow table hash cutCheck threshold) count)
    (bound : index < count) (lookup : table index = some row) :
    row.description.Family hash threshold := by
  have property := CheckedChunks.properties_of_prefix
    (fun _ earlier accepted => row_sound cutSound earlier accepted) checked index bound
  simpa only [RowProperty, lookup] using property

#print axioms edge_condition_sound
#print axioms rule_sound
#print axioms row_sound
#print axioms family_of_prefix
end GoFormal.SankoCheckedFrameRows
