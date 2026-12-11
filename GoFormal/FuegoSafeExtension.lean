import GoFormal.FuegoMiaiConnection
import GoFormal.PureEyeStrategy

/-! A safe chain can absorb connected stones while keeping its original eye
rooms. The enlarged wall is counted only after checking actual connectivity;
the final certificate uses the existing PSK mop-up theorem. -/
namespace GoFormal.FuegoSafeExtension
open PureEyeFamily
variable {rows cols : Nat}

/-- Enlarge protected cores, keeping their seeds and the same eye rooms. -/
def enlarge (g : Geometry rows cols) (grow : Core rows cols → Core rows cols)
    (contains : ∀ c ∈ g.cores, c.stones ⊆ (grow c).stones) : Geometry rows cols where
  cores := g.cores.image grow
  rooms := g.rooms
  separate := g.separate
  boundary := by
    intro room chosen p inside q adjacent outside
    obtain ⟨c, chosenCore, member⟩ := Finset.mem_biUnion.mp
      (g.boundary room chosen p inside q adjacent outside)
    exact Finset.mem_biUnion.mpr ⟨grow c, Finset.mem_image.mpr ⟨c, chosenCore, rfl⟩,
      contains c chosenCore member⟩
  vital := by
    intro room chosen p inside
    obtain ⟨c, chosenCore, q, member, adjacent⟩ := g.vital room chosen p inside
    exact ⟨grow c, Finset.mem_image.mpr ⟨c, chosenCore, rfl⟩, q,
      contains c chosenCore member, adjacent⟩
  eyes := by
    intro c chosen
    obtain ⟨old, oldChosen, rfl⟩ := Finset.mem_image.mp chosen
    obtain ⟨a, aChosen, b, bChosen, different, aVital, bVital⟩ := g.eyes old oldChosen
    refine ⟨a, aChosen, b, bChosen, different, ?_, ?_⟩
    · intro p inside
      obtain ⟨q, member, adjacent⟩ := aVital p inside
      exact ⟨q, contains old oldChosen member, adjacent⟩
    · intro p inside
      obtain ⟨q, member, adjacent⟩ := bVital p inside
      exact ⟨q, contains old oldChosen member, adjacent⟩

theorem enlarge_holds {g : Geometry rows cols} {owner : Color} {b : Board rows cols}
    {grow : Core rows cols → Core rows cols}
    (contains : ∀ c ∈ g.cores, c.stones ⊆ (grow c).stones)
    (seeds : ∀ c ∈ g.cores, (grow c).seed = c.seed)
    (holds : Holds g owner b)
    (connected : ∀ c ∈ g.cores, (grow c).stones ⊆ b.component c.seed) :
    Holds (enlarge g grow contains) owner b := by
  constructor
  · intro c chosen
    obtain ⟨old, oldChosen, rfl⟩ := Finset.mem_image.mp chosen
    rw [seeds old oldChosen]
    exact ⟨(holds.1 old oldChosen).1, connected old oldChosen⟩
  · exact holds.2

theorem secure_points_expand {g : Geometry rows cols} {grow : Core rows cols → Core rows cols}
    (contains : ∀ c ∈ g.cores, c.stones ⊆ (grow c).stones) :
    g.securePoints ⊆ (enlarge g grow contains).securePoints := by
  intro p member
  rcases Finset.mem_union.mp member with wall | room
  · obtain ⟨c, chosen, inside⟩ := Finset.mem_biUnion.mp wall
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨grow c, Finset.mem_image.mpr ⟨c, chosen, rfl⟩, contains c chosen inside⟩)
  · exact Finset.mem_union_right _ room

/-- A complete leaf certificate for the enlarged safe wall. No territory is
credited merely because Fuego labels it safe: all old eye geometry, added
connectivity, history, pass safeguards and the area threshold are checked. -/
theorem certificate {g : Geometry rows cols} {grow : Core rows cols → Core rows cols}
    {owner : Color} {komi2 : Int} (s : State rows cols)
    (contains : ∀ c ∈ g.cores, c.stones ⊆ (grow c).stones)
    (seeds : ∀ c ∈ g.cores, (grow c).seed = c.seed)
    (holds : Holds g owner s.board)
    (connected : ∀ c ∈ g.cores, (grow c).stones ⊆ s.board.component c.seed)
    (enough : AreaSufficient (enlarge g grow contains) owner komi2)
    (playing : s.phase = .playing) (valid : s.board.HasLiberties)
    (protection : s.territoryProtected owner g.territory)
    (passes : s.consecutivePasses ≤ 1) (continues : s.staticContinuesFor owner) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
      (Outcome.ThresholdWin owner komi2) s s.terminationRank) := by
  exact PureEyeFamily.certificate enough s playing
    (enlarge_holds contains seeds holds connected) valid protection passes continues

/-- Add a fixed set of stones to one certified core. Its seed stays fixed. -/
def addStones (anchor : Core rows cols) (extra : Finset (Point rows cols))
    (c : Core rows cols) : Core rows cols where
  seed := c.seed
  stones := if c = anchor then c.stones ∪ extra else c.stones

theorem add_contains (anchor : Core rows cols) (extra : Finset (Point rows cols))
    (c : Core rows cols) : c.stones ⊆ (addStones anchor extra c).stones := by
  simp only [addStones]
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

def absorb (g : Geometry rows cols) (anchor : Core rows cols)
    (extra : Finset (Point rows cols)) : Geometry rows cols :=
  enlarge g (addStones anchor extra) (fun c _ => add_contains anchor extra c)

/-- Once a block really belongs to the safe anchor's chain, all its stones
can be protected by the same two eyes. No new eye is assumed for the block. -/
theorem absorb_holds {g : Geometry rows cols} {anchor : Core rows cols}
    {owner : Color} {b : Board rows cols} {block : Point rows cols}
    (holds : Holds g owner b)
    (connected : b.component block = b.component anchor.seed) :
    Holds (absorb g anchor (b.component block)) owner b := by
  apply enlarge_holds (fun c _ => add_contains _ _ c) (fun _ _ => rfl) holds
  intro c chosen
  simp only [addStones]
  split
  · next same =>
      subst c
      exact Finset.union_subset (holds.1 anchor chosen).2
        (by rw [connected])
  · exact (holds.1 c chosen).2

/-- The connected block contributes actual protected area to a full PSK
leaf certificate, with the same history and pass safeguards as its anchor. -/
theorem connected_certificate {g : Geometry rows cols} {anchor : Core rows cols}
    {owner : Color} {komi2 : Int} {block : Point rows cols} (s : State rows cols)
    (holds : Holds g owner s.board)
    (connected : s.board.component block = s.board.component anchor.seed)
    (enough : AreaSufficient (absorb g anchor (s.board.component block)) owner komi2)
    (playing : s.phase = .playing) (valid : s.board.HasLiberties)
    (protection : s.territoryProtected owner g.territory)
    (passes : s.consecutivePasses ≤ 1) (continues : s.staticContinuesFor owner) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
      (Outcome.ThresholdWin owner komi2) s s.terminationRank) := by
  exact PureEyeFamily.certificate enough s playing (absorb_holds holds connected)
    valid protection passes continues

/-- A real opponent move, an immediate legal miai response, then a complete
leaf cut. The score test is explicit; the proof supplies connectivity, retained
eyes, PSK history preservation and the post-placement pass safeguards. -/
theorem miai_response_certificate {g : Geometry rows cols} {anchor : Core rows cols}
    {w : FuegoMiaiConnection.Witness rows cols} {owner : Color} {komi2 : Int}
    {s t : State rows cols} {played : Point rows cols}
    (holds : Holds g owner s.board) (chosen : anchor ∈ g.cores)
    (seed : anchor.seed = w.anchor) (valid : s.board.HasLiberties)
    (connections : w.Valid owner s.board) (opponentTurn : s.toMove = owner.other)
    (step : s.play? Rules.sanko (.place played) = some t)
    (connectionHistory : s.territoryProtected owner {w.first, w.second})
    (eyeHistory : s.territoryProtected owner g.territory)
    (outsideFirst : w.first ∉ g.territory) (outsideSecond : w.second ∉ g.territory)
    (score : ∀ p u, (p = w.first ∨ p = w.second) →
      t.play? Rules.sanko (.place p) = some u →
      u.board.component w.anchor = u.board.component w.block →
      AreaSufficient (absorb g anchor (u.board.component w.block)) owner komi2) :
    ∃ p u, (p = w.first ∨ p = w.second) ∧
      t.play? Rules.sanko (.place p) = some u ∧
      Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
        (Outcome.ThresholdWin owner komi2) u u.terminationRank) := by
  obtain ⟨p, u, choice, response, connected, holdsAfter⟩ :=
    FuegoMiaiConnection.respond_using_safe_anchor connections opponentTurn step
      connectionHistory holds chosen seed outsideFirst outsideSecond
  have facts := State.sanko_stone_facts step
  have responseFacts := State.sanko_stone_facts response
  have turn : t.toMove = owner := by simpa [opponentTurn] using facts.toMove
  have historyAfter : t.territoryProtected owner g.territory := by
    apply State.sanko_step_territory_protected (State.stone_step_facts step).1 eyeHistory step
    intro q inside occupied
    rw [facts.board, opponentTurn]
    exact PureEyeFamily.protected_survives_opponent_capture holds
      (Finset.mem_union_right _ inside) occupied facts.empty
  have historyResponse : u.territoryProtected owner g.territory := by
    apply State.sanko_step_territory_protected facts.phase historyAfter response
    intro q _ occupied
    rw [responseFacts.board, turn]
    exact Board.placeAndCapture_retains_own responseFacts.empty occupied
  refine ⟨p, u, choice, response, connected_certificate u holdsAfter ?_
    (score p u choice response connected) responseFacts.phase
    (State.sanko_step_hasLiberties (State.sanko_step_hasLiberties valid step) response)
    historyResponse ?_ ?_⟩
  · rw [seed]
    exact connected.symm
  · rw [responseFacts.passes]
    omega
  · unfold State.staticContinuesFor
    rw [responseFacts.passes]
    omega

/-- When it is already the owner's turn, the first connection point can be
played immediately. The proof includes actual capture, history and scoring. -/
theorem owner_connection_certificate {g : Geometry rows cols} {anchor : Core rows cols}
    {w : FuegoMiaiConnection.Witness rows cols} {owner : Color} {komi2 : Int}
    {s : State rows cols}
    (holds : Holds g owner s.board) (seed : anchor.seed = w.anchor)
    (valid : s.board.HasLiberties) (connections : w.Valid owner s.board)
    (ownerTurn : s.toMove = owner) (playing : s.phase = .playing)
    (connectionHistory : s.territoryProtected owner {w.first, w.second})
    (eyeHistory : s.territoryProtected owner g.territory)
    (outside : w.first ∉ g.territory)
    (score : ∀ u, s.play? Rules.sanko (.place w.first) = some u →
      u.board.component w.anchor = u.board.component w.block →
      AreaSufficient (absorb g anchor (u.board.component w.block)) owner komi2) :
    ∃ u, s.play? Rules.sanko (.place w.first) = some u ∧
      Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
        (Outcome.ThresholdWin owner komi2) u u.terminationRank) := by
  obtain ⟨u, step, connected⟩ := FuegoMiaiConnection.legal_connection
    (by simpa [ownerTurn] using connections) playing
    (by simpa [ownerTurn] using connectionHistory)
  have facts := State.sanko_stone_facts step
  have holdsAfter : Holds g owner u.board := by
    rw [facts.board, ownerTurn]
    exact FuegoMiaiConnection.eyes_preserved_by_external_connection holds outside facts.empty
  have historyAfter : u.territoryProtected owner g.territory := by
    apply State.sanko_step_territory_protected playing eyeHistory step
    intro q _ occupied
    rw [facts.board, ownerTurn]
    exact Board.placeAndCapture_retains_own facts.empty occupied
  refine ⟨u, step, connected_certificate u holdsAfter ?_
    (score u step connected) facts.phase (State.sanko_step_hasLiberties valid step)
    historyAfter ?_ ?_⟩
  · rw [seed]
    exact connected.symm
  · rw [facts.passes]
    omega
  · unfold State.staticContinuesFor
    rw [facts.passes]
    omega

/-- Full miai leaf cut at the original opponent-turn position. It covers
every legal placement, pass and resignation, then uses a real owner connection
and the proved pure-eye cleanup strategy. Score bounds remain explicit. -/
theorem miai_certificate {g : Geometry rows cols} {anchor : Core rows cols}
    {w : FuegoMiaiConnection.Witness rows cols} {owner : Color} {komi2 : Int}
    (s : State rows cols) (playing : s.phase = .playing)
    (holds : Holds g owner s.board) (chosen : anchor ∈ g.cores)
    (seed : anchor.seed = w.anchor) (valid : s.board.HasLiberties)
    (connections : w.Valid owner s.board) (opponentTurn : s.toMove = owner.other)
    (connectionHistory : s.territoryProtected owner {w.first, w.second})
    (eyeHistory : s.territoryProtected owner g.territory)
    (outsideFirst : w.first ∉ g.territory) (outsideSecond : w.second ∉ g.territory)
    (passes : s.consecutivePasses ≤ 1) (continues : s.staticContinuesFor owner)
    (score : ∀ m t, s.play? Rules.sanko m = some t →
      ∀ p u, (p = w.first ∨ p = w.second) →
      t.play? Rules.sanko (.place p) = some u →
      u.board.component w.anchor = u.board.component w.block →
      AreaSufficient (absorb g anchor (u.board.component w.block)) owner komi2) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
      (Outcome.ThresholdWin owner komi2) s s.terminationRank) := by
  classical
  have positive := s.terminationRank_pos playing
  have ownDifferent : s.toMove ≠ owner := by
    rw [opponentTurn]
    cases owner <;> decide
  cases rank : s.terminationRank with
  | zero => omega
  | succ n =>
    have passStep : s.play? Rules.sanko .pass =
        some (s.advance Rules.sanko s.board s.prisoners true) := by
      simp [State.play?, playing, Rules.sanko]
    refine ⟨.respond (by simpa using ownDifferent) ⟨.pass, _, passStep⟩
      (fun m t step => Classical.choice ?_)⟩
    cases m with
    | resign =>
      have finished : t.phase = .finished (.resigned s.toMove) := by
        rw [State.sanko_resign_target playing step]
      refine ⟨.stop ⟨.resigned s.toMove, finished⟩ ⟨.resigned s.toMove, finished⟩ ?_⟩
      intro result atResult
      have equal : result = .resigned s.toMove := Phase.finished.inj (atResult.symm.trans finished)
      simpa [equal, Outcome.ThresholdWin, opponentTurn]
    | place played =>
      obtain ⟨p, u, choice, response, cert⟩ := miai_response_certificate holds chosen seed
        valid connections opponentTurn step connectionHistory eyeHistory outsideFirst outsideSecond
        (score (.place played) t step)
      have facts := State.sanko_stone_facts step
      have turn : t.toMove = owner := by simpa [opponentTurn] using facts.toMove
      have tPositive := t.terminationRank_pos facts.phase
      have progress := State.sanko_step_rank_lt step
      cases n with
      | zero => omega
      | succ k =>
        refine ⟨.choose (by simp [turn]) (.place p) ⟨u, response⟩ ?_⟩
        intro v successor
        have same : v = u := Option.some.inj (successor.symm.trans response)
        subst v
        have progressAgain := State.sanko_step_rank_lt response
        exact (Classical.choice cert).weaken (by omega)
    | pass =>
      have passFacts := State.sanko_pass_facts playing step
      have targetPlaying := State.safe_opponent_pass_keeps_playing playing passes ownDifferent continues step
      have turn : t.toMove = owner := by simpa [opponentTurn] using passFacts.toMove
      have historyAfter {points : Finset (Point rows cols)}
          (history : s.territoryProtected owner points) : t.territoryProtected owner points := by
        apply State.sanko_step_territory_protected playing history step
        intro q _ occupied
        rw [passFacts.board]
        exact occupied
      obtain ⟨u, response, cert⟩ := owner_connection_certificate
        (by simpa [passFacts.board] using holds) seed
        (by simpa [passFacts.board] using valid)
        (by simpa [passFacts.board] using connections) turn targetPlaying
        (historyAfter connectionHistory) (historyAfter eyeHistory) outsideFirst
        (fun u response connected => score .pass t step w.first u (Or.inl rfl) response connected)
      have tPositive := t.terminationRank_pos targetPlaying
      have progress := State.sanko_step_rank_lt step
      cases n with
      | zero => omega
      | succ k =>
        refine ⟨.choose (by simp [turn]) (.place w.first) ⟨u, response⟩ ?_⟩
        intro v successor
        have same : v = u := Option.some.inj (successor.symm.trans response)
        subst v
        have progressAgain := State.sanko_step_rank_lt response
        exact (Classical.choice cert).weaken (by omega)

#print axioms enlarge_holds
#print axioms secure_points_expand
#print axioms certificate
#print axioms absorb_holds
#print axioms connected_certificate
#print axioms miai_response_certificate
#print axioms owner_connection_certificate
#print axioms miai_certificate
end GoFormal.FuegoSafeExtension
