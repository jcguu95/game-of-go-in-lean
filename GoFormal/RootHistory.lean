import GoFormal.SankoTransitions

/-! Exact history contracts for shared root strategies. Positive requirements
block omitted opponent moves. A predicate on every recorded board discharges
selected-move freshness and static-leaf protection, including after captures.
Native hashes are never equality proofs. -/
namespace GoFormal.State
variable {rows cols : Nat}

def BoardsSeen (s : State rows cols) (boards : List (Board rows cols)) : Prop :=
  ∀ board ∈ boards, ∃ past ∈ s.history, past.board = board

def CurrentRecorded (s : State rows cols) : Prop :=
  ∃ past ∈ s.history, past.board = s.board

theorem sanko_history_extension {s t : State rows cols} {move : Move rows cols}
    (playing : s.phase = .playing) (step : s.play? Rules.sanko move = some t) :
    ∀ past ∈ s.history, past ∈ t.history := by
  cases move with
  | place p =>
      have facts := sanko_stone_facts step
      intro past member
      rw [facts.history]
      exact List.mem_cons_of_mem _ member
  | pass =>
      have facts := sanko_pass_facts playing step
      intro past member
      rw [facts.history]
      exact List.mem_cons_of_mem _ member
  | resign =>
      rw [sanko_resign_target playing step]
      exact fun _ member => member

theorem current_recorded_sanko_step {s t : State rows cols} {move : Move rows cols}
    (playing : s.phase = .playing) (recorded : s.CurrentRecorded)
    (step : s.play? Rules.sanko move = some t) : t.CurrentRecorded := by
  cases move with
  | place p =>
      have facts := sanko_stone_facts step
      exact ⟨_, by rw [facts.history]; exact List.mem_cons_self, rfl⟩
  | pass =>
      have facts := sanko_pass_facts playing step
      exact ⟨_, by rw [facts.history]; exact List.mem_cons_self, rfl⟩
  | resign =>
      rw [sanko_resign_target playing step]
      exact recorded

/-- A child may require an older guarded board, the source board, or the
newly recorded target board. Each case is proved against actual snapshots. -/
theorem boards_seen_sanko_step {s t : State rows cols} {move : Move rows cols}
    {required childRequired : List (Board rows cols)}
    (playing : s.phase = .playing) (recorded : s.CurrentRecorded)
    (seen : s.BoardsSeen required) (step : s.play? Rules.sanko move = some t)
    (coverage : ∀ board ∈ childRequired,
      board ∈ required ∨ board = s.board ∨ board = t.board) : t.BoardsSeen childRequired := by
  intro board member
  rcases coverage board member with old | source | target
  · obtain ⟨past, present, same⟩ := seen board old
    exact ⟨past, sanko_history_extension playing step past present, same⟩
  · obtain ⟨past, present, same⟩ := recorded
    exact ⟨past, sanko_history_extension playing step past present, same.trans source.symm⟩
  · obtain ⟨past, present, same⟩ := current_recorded_sanko_step playing recorded step
    exact ⟨past, present, same.trans target.symm⟩

/-- A positive guard blocks the exact repeated board. No hash injectivity
or native PSK exclusion label enters this proof. -/
theorem repetition_forbidden_of_seen {s : State rows cols} {required : List (Board rows cols)}
    (seen : s.BoardsSeen required) {board : Board rows cols} (member : board ∈ required)
    (next : Color) : s.repetitionForbidden Rules.sanko board next true := by
  exact seen board member

/-- The predicate can describe an exact set of forbidden boards, a proved
conservative filter, or protection of selected points. It is checked against
every actual history snapshot; it is not a native history label. -/
def HistoryAllows (s : State rows cols) (allowed : Board rows cols → Prop) : Prop :=
  ∀ past ∈ s.history, allowed past.board

structure HistoryContract (s : State rows cols) (required : List (Board rows cols))
    (allowed : Board rows cols → Prop) : Prop where
  current : s.CurrentRecorded
  seen : s.BoardsSeen required
  allows : s.HistoryAllows allowed

theorem initial_history_contract {allowed : Board rows cols → Prop}
    (emptyAllowed : allowed Board.empty) :
    (State.initial : State rows cols).HistoryContract [] allowed := by
  refine ⟨⟨{ board := Board.empty, toMove := .black },
    by simp [initial, fromBoard], rfl⟩, ?_, ?_⟩
  · intro board member
    cases member
  · intro past member
    have same : past = { board := Board.empty, toMove := .black } := by
      simpa [initial, fromBoard] using member
    subst past
    exact emptyAllowed

theorem history_allows_sanko_step {s t : State rows cols} {move : Move rows cols}
    {allowed childAllowed : Board rows cols → Prop}
    (playing : s.phase = .playing) (allows : s.HistoryAllows allowed)
    (step : s.play? Rules.sanko move = some t)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed t.board) : t.HistoryAllows childAllowed := by
  intro past member
  cases move with
  | place p =>
      have facts := sanko_stone_facts step
      rw [facts.history] at member
      rcases List.mem_cons.mp member with same | old
      · subst past
        exact newAllowed
      · exact extension past.board (allows past old)
  | pass =>
      have facts := sanko_pass_facts playing step
      rw [facts.history] at member
      rcases List.mem_cons.mp member with same | old
      · subst past
        exact newAllowed
      · exact extension past.board (allows past old)
  | resign =>
      have target := sanko_resign_target playing step
      rw [target] at member
      exact extension past.board (allows past member)

/-- Old-history inclusion and the new-board check are separate obligations.
Capturing Black stones is permitted whenever the child's actual contract holds. -/
theorem history_contract_sanko_step {s t : State rows cols} {move : Move rows cols}
    {required childRequired : List (Board rows cols)}
    {allowed childAllowed : Board rows cols → Prop}
    (playing : s.phase = .playing) (contract : s.HistoryContract required allowed)
    (step : s.play? Rules.sanko move = some t)
    (coverage : ∀ board ∈ childRequired,
      board ∈ required ∨ board = s.board ∨ board = t.board)
    (extension : ∀ board, allowed board → childAllowed board)
    (newAllowed : childAllowed t.board) : t.HistoryContract childRequired childAllowed := by
  exact ⟨current_recorded_sanko_step playing contract.current step,
    boards_seen_sanko_step playing contract.current contract.seen step coverage,
    history_allows_sanko_step playing contract.allows step extension newAllowed⟩

theorem repetition_clear_of_history_allows {s : State rows cols}
    {allowed : Board rows cols → Prop} (allows : s.HistoryAllows allowed)
    {board : Board rows cols} (excluded : ¬allowed board) (next : Color) :
    ¬s.repetitionForbidden Rules.sanko board next true := by
  change ¬∃ past ∈ s.history, past.board = board
  rintro ⟨past, member, same⟩
  exact excluded (same ▸ allows past member)

/-- A static leaf needs protection only on its own territory. The rest of the
board may have experienced captures and recaptures. -/
theorem territory_protected_of_history_allows {s : State rows cols}
    {allowed : Board rows cols → Prop} {owner : Color}
    {territory : Finset (Point rows cols)} (allows : s.HistoryAllows allowed)
    (protects : ∀ board, allowed board → ∀ p ∈ territory,
      board p = some owner → s.board p = some owner) :
    s.territoryProtected owner territory := by
  intro past member
  exact protects past.board (allows past member)

theorem legal_place_of_history_allows {s : State rows cols}
    {allowed : Board rows cols → Prop} {p : Point rows cols}
    {board : Board rows cols} {prisoners : Prisoners}
    (playing : s.phase = .playing) (allows : s.HistoryAllows allowed)
    (stone : s.stoneResult? Rules.sanko p = some (board, prisoners))
    (excluded : ¬allowed board) :
    s.play? Rules.sanko (.place p) =
      some (s.advance Rules.sanko board prisoners false) := by
  have fresh := repetition_clear_of_history_allows allows excluded s.toMove.other
  simp [play?, playing, stone, fresh]

#print axioms repetition_forbidden_of_seen
#print axioms history_contract_sanko_step
#print axioms legal_place_of_history_allows
#print axioms territory_protected_of_history_allows
end GoFormal.State
