import GoFormal.SankoRootCertificate

/-! A legal Black opening is a genuine root choice. The following lift retains
the exact resulting board/history and the complete opponent continuation. -/
namespace GoFormal.SankoOpening
variable {rows cols : Nat}

def target (p : Point rows cols) : State rows cols :=
  let s : State rows cols := State.initial
  s.advance Rules.sanko (s.board.placeAndCapture s.toMove p)
    (s.prisoners.add s.toMove ((s.board.set p (some s.toMove)).capturedBy s.toMove p).card) false

theorem initial_place_step {p q : Point rows cols} (adjacent : Adjacent p q) :
    (State.initial : State rows cols).play? Rules.sanko (.place p) = some (target p) := by
  let s : State rows cols := State.initial
  let after := s.board.placeAndCapture s.toMove p
  have different : q ≠ p := by
    intro same
    subst q
    exact not_adjacent_self p adjacent
  have empty : s.board p = none := rfl
  have free : after q = none := Board.placeAndCapture_empty_of_other (by rfl) different
  have liberty : (after.liberties (after.component p)).Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, free, p,
      after.root_mem_flood p _, adjacent⟩⟩
  have protection : s.territoryProtected s.toMove Finset.univ := by
    simp [s, State.territoryProtected, State.initial, State.fromBoard]
  have stone := State.stone_result_sanko_of_liberty empty liberty
  exact State.legal_place_of_territory_protected s rfl protection (Finset.mem_univ _) empty
    stone (Board.placeAndCapture_played s.board s.toMove p)

theorem lift_after_opening {p q : Point rows cols} (adjacent : Adjacent p q) (komi2 : Int)
    (continuation : Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) (target p) (target p).terminationRank)) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) (State.initial : State rows cols)
      (State.initial : State rows cols).terminationRank) := by
  obtain ⟨child⟩ := continuation
  have actual := initial_place_step adjacent
  have decrease := State.sanko_step_rank_lt actual
  cases budgetEq : (State.initial : State rows cols).terminationRank with
  | zero => omega
  | succ budget =>
      refine ⟨.choose rfl (.place p) ⟨target p, actual⟩ ?_⟩
      intro other step
      have same : other = target p := Option.some.inj (step.symm.trans actual)
      subst other
      exact child.weaken (by omega)

theorem five_five_C3_legal :
    (State.initial : State 5 5).Legal Rules.sanko (.place (2, 2)) :=
  ⟨_, initial_place_step (q := (2, 3)) (by decide)⟩

#print axioms initial_place_step
#print axioms lift_after_opening
#print axioms five_five_C3_legal
end GoFormal.SankoOpening
