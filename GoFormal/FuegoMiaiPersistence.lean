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

theorem valid_after_owner_misses {w : Witness rows cols} {owner : Color}
    {b : Board rows cols} (valid : w.Valid owner b) {played : Point rows cols}
    (vacant : b played = none) (missFirst : w.first ≠ played)
    (missSecond : w.second ≠ played) :
    w.Valid owner (b.placeAndCapture owner played) := by
  apply valid_after_retained valid
  · intro p member
    exact Board.placeAndCapture_retains_own vacant
      ((b.component_color member).symm.trans valid.1)
  · intro p member
    exact Board.placeAndCapture_retains_own vacant
      ((b.component_color member).symm.trans valid.2.1)
  · exact Board.placeAndCapture_empty_of_other (mover := owner)
      (Finset.mem_filter.mp valid.2.2.2.1).2.1 missFirst
  · exact Board.placeAndCapture_empty_of_other (mover := owner)
      (Finset.mem_filter.mp valid.2.2.2.2.1).2.1 missSecond

/-- An opponent move and an immediate owner response preserve any other miai
pair whose two points they both avoid, including both capture operations. -/
theorem valid_after_response_misses {w : Witness rows cols} {owner : Color}
    {b : Board rows cols} (valid : w.Valid owner b) {attack reply : Point rows cols}
    (attackVacant : b attack = none)
    (attackFirst : w.first ≠ attack) (attackSecond : w.second ≠ attack)
    (replyVacant : b.placeAndCapture owner.other attack reply = none)
    (replyFirst : w.first ≠ reply) (replySecond : w.second ≠ reply) :
    w.Valid owner ((b.placeAndCapture owner.other attack).placeAndCapture owner reply) := by
  exact valid_after_owner_misses
    (valid_after_opponent_misses valid attackVacant attackFirst attackSecond)
    replyVacant replyFirst replySecond

end GoFormal.FuegoMiaiConnection
