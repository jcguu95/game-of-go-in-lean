import GoFormal.GuardedStrategyJoin

/-! Compact accumulation of independently checked data chunks.

There is one Boolean acceptance theorem per chunk, rather than one named
theorem per row. The final induction also requires a proved `rowSound` theorem.
This module does not supply Sanko row soundness or accept a native verdict. -/
namespace GoFormal.CheckedChunks

def checkRange (checker : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all fun offset => checker (start + offset)

theorem checkRange_correct (checker : Nat → Bool) (start count : Nat) :
    checkRange checker start count = true ↔
      ∀ offset, offset < count → checker (start + offset) = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range]

def PrefixAccepted (checker : Nat → Bool) (count : Nat) : Prop :=
  ∀ index, index < count → checker index = true

theorem prefix_zero (checker : Nat → Bool) : PrefixAccepted checker 0 := by
  intro index bound
  omega

/-- The next chunk extends an already checked prefix. Its earlier references
must be checked by `checker`; the prefix theorem is not a substitute for them. -/
theorem append_prefix {checker : Nat → Bool} {start count : Nat}
    (earlier : PrefixAccepted checker start)
    (chunk : checkRange checker start count = true) :
    PrefixAccepted checker (start + count) := by
  have accepted := (checkRange_correct checker start count).mp chunk
  intro index bound
  by_cases old : index < start
  · exact earlier index old
  · have offset : index - start < count := by omega
    have same : start + (index - start) = index := by omega
    simpa only [same] using accepted (index - start) offset

/-- A kernel-proved row checker discharges one rule using only earlier rows.
For a Sanko instantiation, `property index` is the guarded strategy family,
and `rowSound` must prove actual moves, history transfer and static conditions. -/
theorem properties_of_prefix {checker : Nat → Bool} {property : Nat → Prop} {count : Nat}
    (rowSound : ∀ index, (∀ child, child < index → property child) →
      checker index = true → property index)
    (checked : PrefixAccepted checker count) :
    ∀ index, index < count → property index := by
  intro index
  induction index using Nat.strong_induction_on with
  | ind index ih =>
      intro bound
      exact rowSound index (fun child earlier =>
        ih child earlier (Nat.lt_trans earlier bound)) (checked index bound)

#print axioms append_prefix
#print axioms properties_of_prefix
end GoFormal.CheckedChunks
