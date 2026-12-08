import GoFormal.BoundedLocalRegion
import GoFormal.CaptureInvariant

/-! Equivalent finite board operations. Neighbors have at most four entries;
closure stops at a checked fixed point. Every equality is proved against the
original board model, so the Sanko rules and certificate goal stay unchanged. -/
namespace GoFormal.Board
variable {rows cols : Nat}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private def upNeighbor (p : Point rows cols) : Finset (Point rows cols) :=
  if h : 0 < p.1.val then {((⟨p.1.val - 1, by omega⟩ : Fin rows), p.2)} else ∅

private def downNeighbor (p : Point rows cols) : Finset (Point rows cols) :=
  if h : p.1.val + 1 < rows then {((⟨p.1.val + 1, h⟩ : Fin rows), p.2)} else ∅

private def leftNeighbor (p : Point rows cols) : Finset (Point rows cols) :=
  if h : 0 < p.2.val then {(p.1, (⟨p.2.val - 1, by omega⟩ : Fin cols))} else ∅

private def rightNeighbor (p : Point rows cols) : Finset (Point rows cols) :=
  if h : p.2.val + 1 < cols then {(p.1, (⟨p.2.val + 1, h⟩ : Fin cols))} else ∅

def fastNeighbors (p : Point rows cols) : Finset (Point rows cols) :=
  upNeighbor p ∪ downNeighbor p ∪ leftNeighbor p ∪ rightNeighbor p

theorem mem_fastNeighbors (p q : Point rows cols) : q ∈ fastNeighbors p ↔ Adjacent p q := by
  have up : q ∈ upNeighbor p ↔ p.2.val = q.2.val ∧ q.1.val + 1 = p.1.val := by
    unfold upNeighbor
    split_ifs with positive
    · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨row, col⟩
        exact ⟨col.symm, by omega⟩
      · rintro ⟨col, row⟩
        exact ⟨by omega, col.symm⟩
    · simp only [Finset.notMem_empty]
      constructor
      · intro impossible
        exact impossible.elim
      · rintro ⟨_, row⟩
        omega
  have down : q ∈ downNeighbor p ↔ p.2.val = q.2.val ∧ p.1.val + 1 = q.1.val := by
    unfold downNeighbor
    split_ifs with bounded
    · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨row, col⟩
        exact ⟨col.symm, row.symm⟩
      · rintro ⟨col, row⟩
        exact ⟨row.symm, col.symm⟩
    · simp only [Finset.notMem_empty]
      constructor
      · intro impossible
        exact impossible.elim
      · rintro ⟨_, row⟩
        have qBound := q.1.isLt
        omega
  have left : q ∈ leftNeighbor p ↔ p.1.val = q.1.val ∧ q.2.val + 1 = p.2.val := by
    unfold leftNeighbor
    split_ifs with positive
    · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨row, col⟩
        exact ⟨row.symm, by omega⟩
      · rintro ⟨row, col⟩
        exact ⟨row.symm, by omega⟩
    · simp only [Finset.notMem_empty]
      constructor
      · intro impossible
        exact impossible.elim
      · rintro ⟨_, col⟩
        omega
  have right : q ∈ rightNeighbor p ↔ p.1.val = q.1.val ∧ p.2.val + 1 = q.2.val := by
    unfold rightNeighbor
    split_ifs with bounded
    · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨row, col⟩
        exact ⟨row.symm, col.symm⟩
      · rintro ⟨row, col⟩
        exact ⟨row.symm, col.symm⟩
    · simp only [Finset.notMem_empty]
      constructor
      · intro impossible
        exact impossible.elim
      · rintro ⟨_, col⟩
        have qBound := q.2.isLt
        omega
  simp only [fastNeighbors, Finset.mem_union, up, down, left, right, Adjacent, Fin.ext_iff]
  tauto

theorem fastNeighbors_eq (p : Point rows cols) : fastNeighbors p = neighbors p := by
  ext q
  simp [neighbors, mem_fastNeighbors]

def fastExpand (b : Board rows cols) (s : Finset (Point rows cols)) : Finset (Point rows cols) :=
  s ∪ s.biUnion (fun p => (fastNeighbors p).filter (fun q => b p = b q))

theorem fastExpand_eq (b : Board rows cols) (s : Finset (Point rows cols)) :
    b.fastExpand s = b.expand s := by
  ext q
  simp [fastExpand, expand, colorGraph, mem_fastNeighbors]

def expandIter (b : Board rows cols) (s : Finset (Point rows cols)) : Nat → Finset (Point rows cols)
  | 0 => s
  | n + 1 => b.expandIter (b.expand s) n

theorem expandIter_succ (b : Board rows cols) (s : Finset (Point rows cols)) (n : Nat) :
    b.expandIter s (n + 1) = b.expand (b.expandIter s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      change b.expandIter (b.expand s) (n + 1) = b.expand (b.expandIter (b.expand s) n)
      exact ih (b.expand s)

theorem expandIter_fixed (b : Board rows cols) (s : Finset (Point rows cols))
    (fixed : b.expand s = s) (n : Nat) : b.expandIter s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expandIter, fixed, ih]

def fastClose (b : Board rows cols) (s : Finset (Point rows cols)) : Nat → Finset (Point rows cols)
  | 0 => s
  | n + 1 =>
      let next := b.fastExpand s
      if next = s then s else b.fastClose next n

theorem fastClose_eq (b : Board rows cols) (s : Finset (Point rows cols)) (n : Nat) :
    b.fastClose s n = b.expandIter s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      change (if b.fastExpand s = s then s else b.fastClose (b.fastExpand s) n) =
        b.expandIter s (n + 1)
      by_cases fixed : b.fastExpand s = s
      · have oldFixed : b.expand s = s := by simpa only [fastExpand_eq] using fixed
        rw [ite_eq_left fixed, expandIter, oldFixed]
        exact (expandIter_fixed b s oldFixed n).symm
      · rw [ite_eq_right fixed, ih, fastExpand_eq]
        rfl

def fastComponent (b : Board rows cols) (p : Point rows cols) : Finset (Point rows cols) :=
  b.fastClose {p} (rows * cols)

theorem fastComponent_eq (b : Board rows cols) (p : Point rows cols) :
    b.fastComponent p = b.component p := by
  have same (n : Nat) : b.expandIter {p} n = b.flood p n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [expandIter_succ, flood, ih]
  exact (fastClose_eq b {p} (rows * cols)).trans (same _)

def fastLiberties (b : Board rows cols) (s : Finset (Point rows cols)) : Finset (Point rows cols) :=
  (s.biUnion fastNeighbors).filter (fun q => b q = none)

theorem fastLiberties_eq (b : Board rows cols) (s : Finset (Point rows cols)) :
    b.fastLiberties s = b.liberties s := by
  ext q
  simp only [fastLiberties, liberties, Finset.mem_filter, Finset.mem_biUnion,
    mem_fastNeighbors, Finset.mem_univ, true_and]
  tauto

def fastCapturedBy (b : Board rows cols) (mover : Color) (p : Point rows cols) :
    Finset (Point rows cols) :=
  (fastNeighbors p).biUnion fun q =>
    if b q = some mover.other ∧ b.fastLiberties (b.fastComponent q) = ∅
    then b.fastComponent q else ∅

theorem fastCapturedBy_eq (b : Board rows cols) (mover : Color) (p : Point rows cols) :
    b.fastCapturedBy mover p = b.capturedBy mover p := by
  simp only [fastCapturedBy, capturedBy, fastNeighbors_eq, fastComponent_eq, fastLiberties_eq]

def fastPlaceAndCapture (b : Board rows cols) (mover : Color) (p : Point rows cols) :
    Board rows cols :=
  let placed := b.set p (some mover)
  placed.erase (placed.fastCapturedBy mover p)

theorem fastPlaceAndCapture_eq (b : Board rows cols) (mover : Color) (p : Point rows cols) :
    b.fastPlaceAndCapture mover p = b.placeAndCapture mover p := by
  simp only [fastPlaceAndCapture, placeAndCapture, fastCapturedBy_eq]

#print axioms fastComponent_eq
#print axioms fastCapturedBy_eq
#print axioms fastPlaceAndCapture_eq
end GoFormal.Board
