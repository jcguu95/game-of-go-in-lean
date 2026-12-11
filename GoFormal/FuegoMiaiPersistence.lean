import GoFormal.FuegoMiaiConnection

/-! Preservation obligations for several disjoint Fuego miai pairs.
These lemmas preserve another pair after actual capture operations; they do not
yet provide a complete multi-pair strategy or a territory-scoring certificate. -/
namespace GoFormal.FuegoMiaiConnection
variable {rows cols : Nat}

theorem valid_after_retained {w : Witness rows cols} {owner : Color}
    {before after : Board rows cols} (valid : w.Valid owner before)
    (anchorRetained : ∀ p ∈ before.component w.anchor, after p = some owner)
    (blockRetained : ∀ p ∈ before.component w.block, after p = some owner)
    (firstVacant : after w.first = none) (secondVacant : after w.second = none) :
    w.Valid owner after := by
  obtain ⟨anchor, block, distinct, firstAnchor, secondAnchor, firstBlock, secondBlock⟩ := valid
  refine ⟨?_, ?_, distinct,
    Board.liberty_of_chain_retained firstAnchor firstVacant anchorRetained,
    Board.liberty_of_chain_retained secondAnchor secondVacant anchorRetained,
    Board.liberty_of_chain_retained firstBlock firstVacant blockRetained,
    Board.liberty_of_chain_retained secondBlock secondVacant blockRetained⟩
  · exact anchorRetained w.anchor (before.root_mem_flood w.anchor _)
  · exact blockRetained w.block (before.root_mem_flood w.block _)

theorem valid_after_opponent_misses {w : Witness rows cols} {owner : Color}
    {b : Board rows cols} (valid : w.Valid owner b) {played : Point rows cols}
    (vacant : b played = none) (missFirst : w.first ≠ played)
    (missSecond : w.second ≠ played) :
    w.Valid owner (b.placeAndCapture owner.other played) := by
  have retained := chains_survive valid vacant
  exact valid_after_retained valid retained.1 retained.2
    (Board.placeAndCapture_empty_of_other (mover := owner.other)
      (Finset.mem_filter.mp valid.2.2.2.1).2.1 missFirst)
    (Board.placeAndCapture_empty_of_other (mover := owner.other)
      (Finset.mem_filter.mp valid.2.2.2.2.1).2.1 missSecond)

end GoFormal.FuegoMiaiConnection
