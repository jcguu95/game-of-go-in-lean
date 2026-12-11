import GoFormal.SankoTransitions

/-! First proof obligation for Fuego's `Find2Connections` mechanism.
Two distinct vacant connection points protect both participating chains against
one opponent placement. A connection into a chain with a spare liberty is legal
under actual PSK when the connection points satisfy exact historical protection.
This does not yet establish a complete safe-territory or seki leaf theorem. -/
namespace GoFormal.FuegoMiaiConnection
variable {rows cols : Nat}

structure Witness (rows cols : Nat) where
  anchor : Point rows cols
  block : Point rows cols
  first : Point rows cols
  second : Point rows cols

def Witness.Valid (w : Witness rows cols) (owner : Color) (b : Board rows cols) : Prop :=
  b w.anchor = some owner ∧ b w.block = some owner ∧ w.first ≠ w.second ∧
  w.first ∈ b.liberties (b.component w.anchor) ∧
  w.second ∈ b.liberties (b.component w.anchor) ∧
  w.first ∈ b.liberties (b.component w.block) ∧
  w.second ∈ b.liberties (b.component w.block)

instance (w : Witness rows cols) (owner : Color) (b : Board rows cols) :
    Decidable (w.Valid owner b) := by
  unfold Witness.Valid
  infer_instance

def check (w : Witness rows cols) (owner : Color) (b : Board rows cols) : Bool :=
  decide (w.Valid owner b)

theorem check_correct (w : Witness rows cols) (owner : Color) (b : Board rows cols) :
    check w owner b = true ↔ w.Valid owner b := by
  simp [check]

/-- Both old chains survive the actual opponent capture operation. -/
theorem chains_survive {w : Witness rows cols} {owner : Color} {b : Board rows cols}
    (valid : w.Valid owner b) {played : Point rows cols} (vacant : b played = none) :
    (∀ p ∈ b.component w.anchor, b.placeAndCapture owner.other played p = some owner) ∧
    (∀ p ∈ b.component w.block, b.placeAndCapture owner.other played p = some owner) := by
  obtain ⟨anchor, block, distinct, firstAnchor, secondAnchor, firstBlock, secondBlock⟩ := valid
  constructor
  · intro p member
    exact Board.chain_survives_opponent_capture anchor vacant firstAnchor secondAnchor distinct member
  · intro p member
    exact Board.chain_survives_opponent_capture block vacant firstBlock secondBlock distinct member

/-- One common connection point is still vacant and adjacent to both retained
chains after the opponent's complete placement-and-capture operation. -/
theorem remaining_connection {w : Witness rows cols} {owner : Color} {b : Board rows cols}
    (valid : w.Valid owner b) {played : Point rows cols} (vacant : b played = none) :
    ∃ p, (p = w.first ∨ p = w.second) ∧
      p ∈ (b.placeAndCapture owner.other played).liberties
        ((b.placeAndCapture owner.other played).component w.anchor) ∧
      p ∈ (b.placeAndCapture owner.other played).liberties
        ((b.placeAndCapture owner.other played).component w.block) := by
  have retained := chains_survive valid vacant
  obtain ⟨_, _, distinct, firstAnchor, secondAnchor, firstBlock, secondBlock⟩ := valid
  have keep {p : Point rows cols} (different : p ≠ played)
      (a : p ∈ b.liberties (b.component w.anchor))
      (z : p ∈ b.liberties (b.component w.block)) :
      p ∈ (b.placeAndCapture owner.other played).liberties
        ((b.placeAndCapture owner.other played).component w.anchor) ∧
      p ∈ (b.placeAndCapture owner.other played).liberties
        ((b.placeAndCapture owner.other played).component w.block) := by
    have empty := Board.placeAndCapture_empty_of_other (mover := owner.other)
      (Finset.mem_filter.mp a).2.1 different
    exact ⟨Board.liberty_of_chain_retained a empty retained.1,
      Board.liberty_of_chain_retained z empty retained.2⟩
  by_cases same : w.first = played
  · exact ⟨w.second, Or.inr rfl, keep
      (by intro equal; exact distinct (same.trans equal.symm)) secondAnchor secondBlock⟩
  · exact ⟨w.first, Or.inl rfl, keep same firstAnchor firstBlock⟩

/-- A common connection point really joins both chains in the Go engine. -/
theorem connection_joins {b : Board rows cols} {owner : Color}
    {anchor block played : Point rows cols}
    (anchorColor : b anchor = some owner) (blockColor : b block = some owner)
    (anchorLib : played ∈ b.liberties (b.component anchor))
    (blockLib : played ∈ b.liberties (b.component block)) :
    (b.placeAndCapture owner played).component anchor =
      (b.placeAndCapture owner played).component block := by
  have vacant := (Finset.mem_filter.mp anchorLib).2.1
  let after := b.placeAndCapture owner played
  have joins {seed : Point rows cols} (color : b seed = some owner)
      (lib : played ∈ b.liberties (b.component seed)) : played ∈ after.component seed := by
    obtain ⟨_, _, a, member, adjacent⟩ := Finset.mem_filter.mp lib
    have retained : ∀ q ∈ b.component seed, after q = some owner := by
      intro q inside
      exact Board.placeAndCapture_retains_own vacant ((b.component_color inside).symm.trans color)
    exact after.component_closed (Board.component_subset_of_component_retained retained member)
      ⟨adjacent, (retained a member).trans
        (Board.placeAndCapture_played b owner played).symm⟩
  exact (after.component_eq_of_mem (joins anchorColor anchorLib)).symm.trans
    (after.component_eq_of_mem (joins blockColor blockLib))

/-- PSK is discharged by a concrete history condition, not assumed away.
This is one connection move, not an indefinitely reusable miai strategy. -/
theorem legal_connection {w : Witness rows cols} {s : State rows cols}
    (valid : w.Valid s.toMove s.board) (playing : s.phase = .playing)
    (protection : s.territoryProtected s.toMove {w.first, w.second}) :
    ∃ t, s.play? Rules.sanko (.place w.first) = some t ∧
      t.board.component w.anchor = t.board.component w.block := by
  obtain ⟨anchor, block, distinct, firstAnchor, secondAnchor, firstBlock, _⟩ := valid
  obtain ⟨_, vacant, a, member, adjacent⟩ := Finset.mem_filter.mp firstAnchor
  have legal := s.legal_sanko_anchor_place playing protection (by simp) vacant anchor
    ⟨a, member, adjacent_symm adjacent⟩ secondAnchor (Ne.symm distinct)
  obtain ⟨t, step⟩ := legal
  refine ⟨t, step, ?_⟩
  rw [(State.sanko_stone_facts step).board]
  exact connection_joins anchor block firstAnchor firstBlock

/-- Two connection points and a third liberty leave both a connection and a
different reserve after one arbitrary opponent placement. The reserve is needed
for actual no-suicide legality, not merely geometric connectivity. -/
theorem remaining_pair {w : Witness rows cols} {owner : Color} {b : Board rows cols}
    (valid : w.Valid owner b) {spare played : Point rows cols}
    (spareLib : spare ∈ b.liberties (b.component w.anchor))
    (spareFirst : spare ≠ w.first) (spareSecond : spare ≠ w.second) :
    ∃ p q, (p = w.first ∨ p = w.second) ∧ p ≠ played ∧ q ≠ played ∧ q ≠ p ∧
      p ∈ b.liberties (b.component w.anchor) ∧
      p ∈ b.liberties (b.component w.block) ∧
      q ∈ b.liberties (b.component w.anchor) := by
  obtain ⟨_, _, distinct, firstAnchor, secondAnchor, firstBlock, secondBlock⟩ := valid
  by_cases hitFirst : played = w.first
  · exact ⟨w.second, spare, Or.inr rfl,
      by simpa [hitFirst] using Ne.symm distinct,
      by simpa [hitFirst] using spareFirst,
      spareSecond, secondAnchor, secondBlock, spareLib⟩
  · by_cases hitSecond : played = w.second
    · exact ⟨w.first, spare, Or.inl rfl, Ne.symm hitFirst,
        by simpa [hitSecond] using spareSecond,
        spareFirst, firstAnchor, firstBlock, spareLib⟩
    · exact ⟨w.first, w.second, Or.inl rfl, Ne.symm hitFirst,
        Ne.symm hitSecond, Ne.symm distinct, firstAnchor, firstBlock, secondAnchor⟩

/-- One complete miai response in the real PSK game: the opponent may play
anywhere, including elsewhere on the board. We then answer immediately at a
remaining common liberty. This theorem requires exact history protection and
does not license ignoring the response to answer an unrelated ko threat. -/
theorem respond_to_opponent {w : Witness rows cols} {owner : Color}
    {s t : State rows cols} {played spare : Point rows cols}
    (valid : w.Valid owner s.board)
    (opponentTurn : s.toMove = owner.other)
    (step : s.play? Rules.sanko (.place played) = some t)
    (protection : s.territoryProtected owner {w.first, w.second})
    (spareLib : spare ∈ s.board.liberties (s.board.component w.anchor))
    (spareFirst : spare ≠ w.first) (spareSecond : spare ≠ w.second) :
    ∃ p u, (p = w.first ∨ p = w.second) ∧
      t.play? Rules.sanko (.place p) = some u ∧
      u.board.component w.anchor = u.board.component w.block := by
  have facts := State.sanko_stone_facts step
  have board : t.board = s.board.placeAndCapture owner.other played := by
    simpa [opponentTurn] using facts.board
  have turn : t.toMove = owner := by simpa [opponentTurn] using facts.toMove
  have retained := chains_survive valid facts.empty
  have validCopy := valid
  obtain ⟨anchorColor, blockColor, _, firstAnchor, secondAnchor, _, _⟩ := valid
  have anchorAfter : t.board w.anchor = some owner := by
    rw [board]
    exact retained.1 _ (s.board.root_mem_flood w.anchor _)
  have blockAfter : t.board w.block = some owner := by
    rw [board]
    exact retained.2 _ (s.board.root_mem_flood w.block _)
  obtain ⟨p, q, choice, pDifferent, qDifferent, distinct, pAnchor, pBlock, qAnchor⟩ :=
    remaining_pair validCopy spareLib spareFirst spareSecond (played := played)
  have keep {r : Point rows cols} (different : r ≠ played)
      (lib : r ∈ s.board.liberties (s.board.component w.anchor)) :
      r ∈ t.board.liberties (t.board.component w.anchor) := by
    rw [board]
    exact Board.liberty_of_chain_retained lib
      (Board.placeAndCapture_empty_of_other (mover := owner.other)
        (Finset.mem_filter.mp lib).2.1 different) retained.1
  have pAfter := keep pDifferent pAnchor
  have qAfter := keep qDifferent qAnchor
  have pBlockAfter : p ∈ t.board.liberties (t.board.component w.block) := by
    rw [board]
    exact Board.liberty_of_chain_retained pBlock
      (Board.placeAndCapture_empty_of_other (mover := owner.other)
        (Finset.mem_filter.mp pBlock).2.1 pDifferent) retained.2
  have protectedAfter : t.territoryProtected owner {w.first, w.second} := by
    apply State.sanko_step_territory_protected (State.stone_step_facts step).1 protection step
    intro r member occupied
    have vacant : s.board r = none := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with same | same
      · simpa [same] using (Finset.mem_filter.mp firstAnchor).2.1
      · simpa [same] using (Finset.mem_filter.mp secondAnchor).2.1
    rw [vacant] at occupied
    cases occupied
  have inside : p ∈ ({w.first, w.second} : Finset (Point rows cols)) := by
    rcases choice with same | same <;> simp [same]
  obtain ⟨_, vacant, a, member, adjacent⟩ := Finset.mem_filter.mp pAfter
  have legal := t.legal_sanko_anchor_place facts.phase
    (by simpa [turn] using protectedAfter) inside vacant
    (by simpa [turn] using anchorAfter)
    ⟨a, member, adjacent_symm adjacent⟩ qAfter distinct
  obtain ⟨u, response⟩ := legal
  refine ⟨p, u, choice, response, ?_⟩
  rw [(State.sanko_stone_facts response).board, turn]
  exact connection_joins anchorAfter blockAfter pAfter pBlockAfter

/-- A miai connection outside the certified eye rooms preserves all their
reserves. It may capture enemy stones; no fictitious no-capture board is used. -/
theorem eyes_preserved_by_external_connection {g : PureEyeFamily.Geometry rows cols}
    {owner : Color} {b : Board rows cols} {played : Point rows cols}
    (holds : PureEyeFamily.Holds g owner b)
    (outside : played ∉ g.territory) (vacant : b played = none) :
    PureEyeFamily.Holds g owner (b.placeAndCapture owner played) := by
  constructor
  · intro core chosen
    have h := holds.1 core chosen
    refine ⟨Board.placeAndCapture_retains_own vacant h.1, ?_⟩
    exact h.2.trans (Board.component_subset_of_stones h.1
      (fun _ occupied => Board.placeAndCapture_retains_own vacant occupied))
  · intro room chosen
    obtain ⟨q, inside, empty⟩ := holds.2 room chosen
    have different : q ≠ played := by
      intro same
      apply outside
      exact Finset.mem_biUnion.mpr ⟨room, chosen, by simpa [same] using inside⟩
    exact ⟨q, inside, Board.placeAndCapture_empty_of_other empty different⟩

/-- The geometric connection response also preserves an existing pure-eye
certificate. This is the bridge needed before adding connected stones to a
stronger static leaf; it does not itself assert a territory score. -/
theorem respond_preserving_eyes {w : Witness rows cols} {owner : Color}
    {s t : State rows cols} {played spare : Point rows cols}
    {g : PureEyeFamily.Geometry rows cols}
    (valid : w.Valid owner s.board)
    (opponentTurn : s.toMove = owner.other)
    (step : s.play? Rules.sanko (.place played) = some t)
    (protection : s.territoryProtected owner {w.first, w.second})
    (spareLib : spare ∈ s.board.liberties (s.board.component w.anchor))
    (spareFirst : spare ≠ w.first) (spareSecond : spare ≠ w.second)
    (holds : PureEyeFamily.Holds g owner s.board)
    (outsideFirst : w.first ∉ g.territory) (outsideSecond : w.second ∉ g.territory) :
    ∃ p u, (p = w.first ∨ p = w.second) ∧
      t.play? Rules.sanko (.place p) = some u ∧
      u.board.component w.anchor = u.board.component w.block ∧
      PureEyeFamily.Holds g owner u.board := by
  have facts := State.sanko_stone_facts step
  have turn : t.toMove = owner := by simpa [opponentTurn] using facts.toMove
  have holdsAfter : PureEyeFamily.Holds g owner t.board := by
    rw [facts.board, opponentTurn]
    apply PureEyeFamily.holds_after_opponent_capture holds facts.empty
    simpa [facts.board, opponentTurn] using facts.liberty
  obtain ⟨p, u, choice, response, connected⟩ := respond_to_opponent valid opponentTurn step
    protection spareLib spareFirst spareSecond
  refine ⟨p, u, choice, response, connected, ?_⟩
  have responseFacts := State.sanko_stone_facts response
  rw [responseFacts.board, turn]
  apply eyes_preserved_by_external_connection holdsAfter _ responseFacts.empty
  rcases choice with same | same
  · simpa [same] using outsideFirst
  · simpa [same] using outsideSecond

/-- A certified safe anchor supplies the reserve itself. Thus callers using
the existing pure-eye certificate do not need to invent a third connection
point: an empty point in one of its eyes is sufficient. -/
theorem respond_using_safe_anchor {w : Witness rows cols} {owner : Color}
    {s t : State rows cols} {played : Point rows cols}
    {g : PureEyeFamily.Geometry rows cols} {core : PureEyeFamily.Core rows cols}
    (valid : w.Valid owner s.board)
    (opponentTurn : s.toMove = owner.other)
    (step : s.play? Rules.sanko (.place played) = some t)
    (protection : s.territoryProtected owner {w.first, w.second})
    (holds : PureEyeFamily.Holds g owner s.board)
    (chosen : core ∈ g.cores) (seed : core.seed = w.anchor)
    (outsideFirst : w.first ∉ g.territory) (outsideSecond : w.second ∉ g.territory) :
    ∃ p u, (p = w.first ∨ p = w.second) ∧
      t.play? Rules.sanko (.place p) = some u ∧
      u.board.component w.anchor = u.board.component w.block ∧
      PureEyeFamily.Holds g owner u.board := by
  obtain ⟨room, roomChosen, _, _, _, vital, _⟩ := g.eyes core chosen
  obtain ⟨spare, inside, empty⟩ := holds.2 room roomChosen
  obtain ⟨q, qCore, adjacent⟩ := vital spare inside
  have spareInside : spare ∈ g.territory :=
    Finset.mem_biUnion.mpr ⟨room, roomChosen, inside⟩
  have spareLib : spare ∈ s.board.liberties (s.board.component w.anchor) := by
    rw [← seed]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty,
      q, (holds.1 core chosen).2 qCore, adjacent_symm adjacent⟩
  have spareFirst : spare ≠ w.first := by
    intro same
    exact outsideFirst (by simpa [same] using spareInside)
  have spareSecond : spare ≠ w.second := by
    intro same
    exact outsideSecond (by simpa [same] using spareInside)
  exact respond_preserving_eyes valid opponentTurn step protection spareLib
    spareFirst spareSecond holds outsideFirst outsideSecond

#print axioms remaining_connection
#print axioms legal_connection
#print axioms respond_to_opponent
#print axioms respond_preserving_eyes
#print axioms respond_using_safe_anchor
end GoFormal.FuegoMiaiConnection
