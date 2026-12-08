import GoFormal.HistoryFilter

/-! Exact, checked exceptions to a conservative negative history filter.
An exception is data, never permission to repeat a board: each selected target
must avoid every exception, and each edge must check the parent's exceptions
against the child's full predicate. No hash injectivity is assumed. -/
namespace GoFormal.HistoryFilter
variable {rows cols : Nat}

def Summary.AllowedExcept (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (current : Board rows cols) (exceptions : List (Board rows cols))
    (past : Board rows cols) : Prop :=
  (¬summary.MayProduce hash past ∨ past ∈ exceptions) ∧
  ∀ p ∈ summary.territory, past p = some .black → current p = some .black

instance (summary : Summary rows cols) (hash : Board rows cols → Nat)
    (current : Board rows cols) (exceptions : List (Board rows cols)) (past : Board rows cols) :
    Decidable (summary.AllowedExcept hash current exceptions past) := by
  unfold Summary.AllowedExcept
  infer_instance

def exceptionsCovered (exceptions : List (Board rows cols)) (child : Summary rows cols)
    (hash : Board rows cols → Nat) (after : Board rows cols)
    (childExceptions : List (Board rows cols)) : Bool :=
  exceptions.all fun past => decide (child.AllowedExcept hash after childExceptions past)

theorem exceptionsCovered_correct (exceptions : List (Board rows cols))
    (child : Summary rows cols) (hash : Board rows cols → Nat) (after : Board rows cols)
    (childExceptions : List (Board rows cols)) :
    exceptionsCovered exceptions child hash after childExceptions = true ↔
    ∀ past ∈ exceptions, child.AllowedExcept hash after childExceptions past := by
  simp [exceptionsCovered, List.all_eq_true]

theorem allowedExcept_extension {parent child : Summary rows cols}
    {hash : Board rows cols → Nat} {before after : Board rows cols}
    {parentExceptions childExceptions : List (Board rows cols)}
    (edge : EdgeCompatible parent child before after)
    (exceptions : ∀ past ∈ parentExceptions,
      child.AllowedExcept hash after childExceptions past) :
    ∀ past, parent.AllowedExcept hash before parentExceptions past →
      child.AllowedExcept hash after childExceptions past := by
  obtain ⟨dominates, territory, retained⟩ := edge
  intro past allowed
  rcases allowed.1 with excluded | member
  · exact ⟨Or.inl (fun present => excluded (mayProduce_of_dominates dominates present)),
      fun p inside occupied => retained p inside (allowed.2 p (territory inside) occupied)⟩
  · exact exceptions past member

theorem target_excluded_except {summary : Summary rows cols} {hash : Board rows cols → Nat}
    {current target : Board rows cols} {exceptions : List (Board rows cols)}
    (present : summary.MayProduce hash target) (absent : target ∉ exceptions) :
    ¬summary.AllowedExcept hash current exceptions target := by
  intro allowed
  rcases allowed.1 with excluded | member
  · exact excluded present
  · exact absent member

theorem protects_territory_except {summary : Summary rows cols} {hash : Board rows cols → Nat}
    {current : Board rows cols} {exceptions : List (Board rows cols)}
    {territory : Finset (Point rows cols)} (subset : territory ⊆ summary.territory) :
    ∀ past, summary.AllowedExcept hash current exceptions past → ∀ p ∈ territory,
      past p = some .black → current p = some .black := by
  intro past allowed p inside occupied
  exact allowed.2 p (subset inside) occupied

#print axioms allowedExcept_extension
#print axioms target_excluded_except
#print axioms protects_territory_except
end GoFormal.HistoryFilter
