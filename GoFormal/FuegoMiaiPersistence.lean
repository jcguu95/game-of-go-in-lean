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

/-- If the opponent attacks one selected pair and we reply at its other point,
every disjoint pair remains valid. This is the local invariant needed for a
forest of independent miai connections. Legal moves remain separate premises. -/
theorem disjoint_pair_preserved {selected other : Witness rows cols} {owner : Color}
    {b : Board rows cols} (valid : other.Valid owner b)
    (disjoint : Disjoint ({selected.first, selected.second} : Finset (Point rows cols))
      {other.first, other.second}) {attack reply : Point rows cols}
    (attackVacant : b attack = none)
    (attackSelected : attack = selected.first ∨ attack = selected.second)
    (replyVacant : b.placeAndCapture owner.other attack reply = none)
    (replySelected : reply = selected.first ∨ reply = selected.second) :
    other.Valid owner ((b.placeAndCapture owner.other attack).placeAndCapture owner reply) := by
  have avoids {p : Point rows cols} (inside : p ∈ ({selected.first, selected.second} : Finset _)) :
      other.first ≠ p ∧ other.second ≠ p := by
    constructor
    · intro equal
      exact Finset.disjoint_left.mp disjoint inside (by simp [← equal])
    · intro equal
      exact Finset.disjoint_left.mp disjoint inside (by simp [← equal])
  have attackAvoids := avoids (p := attack) (by rcases attackSelected with h | h <;> simp [h])
  have replyAvoids := avoids (p := reply) (by rcases replySelected with h | h <;> simp [h])
  exact valid_after_response_misses valid attackVacant attackAvoids.1 attackAvoids.2
    replyVacant replyAvoids.1 replyAvoids.2

/-- A valid pair has two vacant points. Its C1 historical protection therefore
persists through any legal step; no old owner stone on either point is lost. -/
theorem pair_history_after_step {w : Witness rows cols} {owner : Color}
    {s t : State rows cols} {move : Move rows cols}
    (valid : w.Valid owner s.board)
    (protection : s.territoryProtected owner {w.first, w.second})
    (playing : s.phase = .playing) (step : s.play? Rules.sanko move = some t) :
    t.territoryProtected owner {w.first, w.second} := by
  apply State.sanko_step_territory_protected playing protection step
  intro p inside occupied
  have vacant : s.board p = none := by
    have choice : p = w.first ∨ p = w.second := by simpa using inside
    rcases choice with equal | equal
    · subst p
      exact (Finset.mem_filter.mp valid.2.2.2.1).2.1
    · subst p
      exact (Finset.mem_filter.mp valid.2.2.2.2.1).2.1
  simp [vacant] at occupied

/-- A complete legal attack/response preserves both the geometric witness and
its exact PSK history protection for every disjoint pair. -/
theorem disjoint_pair_response {selected other : Witness rows cols} {owner : Color}
    {s t u : State rows cols} {attack reply : Point rows cols}
    (valid : other.Valid owner s.board)
    (disjoint : Disjoint ({selected.first, selected.second} : Finset (Point rows cols))
      {other.first, other.second})
    (protection : s.territoryProtected owner {other.first, other.second})
    (playing : s.phase = .playing) (opponentTurn : s.toMove = owner.other)
    (attackStep : s.play? Rules.sanko (.place attack) = some t)
    (attackSelected : attack = selected.first ∨ attack = selected.second)
    (replyStep : t.play? Rules.sanko (.place reply) = some u)
    (replySelected : reply = selected.first ∨ reply = selected.second) :
    other.Valid owner u.board ∧ u.territoryProtected owner {other.first, other.second} := by
  have avoids {p : Point rows cols} (inside : p ∈ ({selected.first, selected.second} : Finset _)) :
      other.first ≠ p ∧ other.second ≠ p := by
    constructor
    · intro equal
      exact Finset.disjoint_left.mp disjoint inside (by simp [← equal])
    · intro equal
      exact Finset.disjoint_left.mp disjoint inside (by simp [← equal])
  have attackAvoids := avoids (p := attack) (by rcases attackSelected with h | h <;> simp [h])
  have replyAvoids := avoids (p := reply) (by rcases replySelected with h | h <;> simp [h])
  have attackFacts := State.sanko_stone_facts attackStep
  have replyFacts := State.sanko_stone_facts replyStep
  have validT : other.Valid owner t.board := by
    rw [attackFacts.board, opponentTurn]
    exact valid_after_opponent_misses valid attackFacts.empty attackAvoids.1 attackAvoids.2
  have ownerTurn : t.toMove = owner := by simpa [opponentTurn] using attackFacts.toMove
  constructor
  · rw [replyFacts.board, ownerTurn]
    exact valid_after_owner_misses validT replyFacts.empty replyAvoids.1 replyAvoids.2
  · exact pair_history_after_step validT
      (pair_history_after_step valid protection playing attackStep) attackFacts.phase replyStep

end GoFormal.FuegoMiaiConnection
