import GoFormal.RegionWorldMoves

/-! Scheduling a finite collection of checked local region strategies in
actual Sanko Go. Ready regions are promoted without counting a fictitious Go
move; actual moves decrease the already-proved Go termination rank. -/
namespace GoFormal.RegionComposition
open PureEyeFamily LocalRegion RegionWorld RegionWorldMoves RegionPromotion
variable {rows cols count : Nat}

def measure (s : State rows cols) (active : Finset (Fin count)) : Nat :=
  s.terminationRank * (count + 1) + active.card

theorem move_measure_lt {s t : State rows cols} {m : Move rows cols}
    (step : s.play? Rules.sanko m = some t) (active : Finset (Fin count)) :
    measure t active < measure s active := by
  have progress := State.sanko_step_rank_lt step
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right progress (Nat.succ_pos count)) active.card

theorem promotion_measure_lt (s : State rows cols) {active : Finset (Fin count)}
    {i : Fin count} (chosen : i ∈ active) : measure s (active.erase i) < measure s active := by
  have positive : 0 < active.card := Finset.card_pos.mpr ⟨i, chosen⟩
  have erased := Finset.card_erase_of_mem chosen
  unfold measure
  omega

private theorem rank_successor {s : State rows cols} (playing : s.phase = .playing) :
    ∃ budget, s.terminationRank = budget + 1 := by
  have positive := s.terminationRank_pos playing
  cases value : s.terminationRank with
  | zero => omega
  | succ budget => exact ⟨budget, by omega⟩

private theorem resign_certificate {s t : State rows cols} (playing : s.phase = .playing)
    (white : s.toMove = .white) (step : s.play? Rules.sanko .resign = some t)
    (komi2 : Int) (budget : Nat) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) t budget) := by
  rw [State.sanko_resign_target playing step]
  refine ⟨.stop ⟨.resigned s.toMove, rfl⟩ ⟨.resigned s.toMove, rfl⟩ ?_⟩
  intro result finished
  have same : result = .resigned s.toMove := Phase.finished.inj finished.symm
  subst result
  simp [Outcome.ThresholdWin, white, Color.other]

/-- Checked White-first local winning strategies, protected walls, exact
history protection and C2 jointly imply a complete legal global Black strategy.
The conclusion covers every actual White move and final area scoring. -/
theorem certificate {configs : Fin count → Config rows cols} {g : Geometry rows cols}
    {active : Finset (Fin count)} {packs : ∀ i, Pack (configs i)} {komi2 : Int}
    {s : State rows cols} (world : World g configs active packs komi2 s)
    (white : WhiteTurn configs active packs) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  classical
  have general : ∀ n (g : Geometry rows cols) (active : Finset (Fin count))
      (packs : ∀ i, Pack (configs i)) (s : State rows cols), measure s active = n →
      World g configs active packs komi2 s → WhiteTurn configs active packs →
      Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
        (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro g active packs s rank world white
        by_cases ready : ∃ i ∈ active, (configs i).stopped (packs i).position = true
        · obtain ⟨i, chosen, stopped⟩ := ready
          exact ih (measure s (active.erase i)) (by have progress := promotion_measure_lt s chosen; omega)
            (promote world.holds (readyRegion world i chosen stopped)) (active.erase i) packs s rfl
            (promote_world world i chosen stopped) (white_after_promotion white i)
        · by_cases empty : active = ∅
          · subst active
            exact empty_certificate world
          · have running : ∀ i ∈ active, (configs i).stopped (packs i).position = false := by
              intro i chosen
              cases value : (configs i).stopped (packs i).position with
              | false => rfl
              | true => exact False.elim (ready ⟨i, chosen, value⟩)
            have focused (current : State rows cols) (focusedPacks : ∀ i, Pack (configs i))
                (currentWorld : World g configs active focusedPacks komi2 current)
                (globalBlack : current.toMove = .black) (i : Fin count) (chosen : i ∈ active)
                (localBlack : (focusedPacks i).position.toMove = .black)
                (othersWhite : ∀ j ∈ active, j ≠ i → (focusedPacks j).position.toMove = .white)
                (bound : measure current active ≤ n) :
                Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
                  (Outcome.ThresholdWin .black komi2) current current.terminationRank) := by
              by_cases stopped : (configs i).stopped (focusedPacks i).position = true
              · have allWhite : WhiteTurn configs (active.erase i) focusedPacks := by
                  intro j member
                  exact othersWhite j (Finset.mem_erase.mp member).2 (Finset.mem_erase.mp member).1
                exact ih (measure current (active.erase i))
                  (by have progress := promotion_measure_lt current chosen; omega)
                  (promote currentWorld.holds (readyRegion currentWorld i chosen stopped))
                  (active.erase i) focusedPacks current rfl
                  (promote_world currentWorld i chosen stopped) allWhite
              · have localRunning : (configs i).stopped (focusedPacks i).position = false := by
                  cases value : (configs i).stopped (focusedPacks i).position <;> simp_all
                obtain ⟨played, child, localStep, childWhite⟩ :=
                  black_selection (focusedPacks i) localBlack localRunning
                obtain ⟨target, actual, targetWorld⟩ := black_reply_world currentWorld chosen child
                  localRunning localBlack globalBlack localStep
                have nextWhite := white_after_black othersWhite child childWhite
                obtain ⟨nextCertificate⟩ := ih (measure target active)
                  (by have progress := move_measure_lt actual active; omega) g active
                  (replace configs focusedPacks i child) target rfl targetWorld nextWhite
                obtain ⟨budget, budgetEq⟩ := rank_successor currentWorld.playing
                have progress := State.sanko_step_rank_lt actual
                have childCertificate := nextCertificate.weaken (k := budget) (by omega)
                rw [budgetEq]
                refine ⟨.choose (by simp [globalBlack]) (.place played) ⟨target, actual⟩ ?_⟩
                intro other step
                have same : other = target := Option.some.inj (step.symm.trans actual)
                subst other
                exact childCertificate
            obtain ⟨budget, budgetEq⟩ := rank_successor world.playing
            cases turn : s.toMove with
            | black =>
                obtain ⟨i, chosen⟩ := Finset.ne_empty_iff_nonempty.mp empty
                obtain ⟨child, focusedWorld, childBlack, _⟩ :=
                  simulated_white_pass world white chosen (running i chosen)
                apply focused s (replace configs packs i child) focusedWorld turn i chosen
                  (by simpa using childBlack) ?_ (by omega)
                intro j activeJ different
                rw [replace_other configs packs i j child different]
                exact white j activeJ
            | white =>
                have passStep : s.play? Rules.sanko .pass =
                    some (s.advance Rules.sanko s.board s.prisoners true) := by
                  simp [State.play?, world.playing, Rules.sanko]
                rw [budgetEq]
                refine ⟨.respond (by simp [turn]) ⟨.pass, _, passStep⟩ ?_⟩
                intro move target step
                apply Classical.choice
                have progress := State.sanko_step_rank_lt step
                have finishReply (targetWorld : World g configs active packs komi2 target) :
                    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
                      (Outcome.ThresholdWin .black komi2) target budget) := by
                  obtain ⟨childCertificate⟩ := ih (measure target active)
                    (by have decrease := move_measure_lt step active; omega) g active packs target
                    rfl targetWorld white
                  exact ⟨childCertificate.weaken (by omega)⟩
                cases move with
                | pass => exact finishReply (white_pass_world world turn step)
                | resign => exact resign_certificate world.playing turn step komi2 budget
                | place played =>
                    by_cases inside : played ∈ footprints configs active
                    · obtain ⟨i, chosen, inRegion⟩ := Finset.mem_biUnion.mp inside
                      obtain ⟨child, targetWorld, childBlack⟩ := white_inside_world world white turn
                        chosen inRegion (running i chosen) step
                      have targetBlack : target.toMove = .black := by
                        simpa [turn, Color.other] using (State.sanko_stone_facts step).toMove
                      have otherTurns : ∀ j ∈ active, j ≠ i →
                          (replace configs packs i child j).position.toMove = .white := by
                        intro j activeJ different
                        rw [replace_other configs packs i j child different]
                        exact white j activeJ
                      obtain ⟨childCertificate⟩ := focused target (replace configs packs i child)
                        targetWorld targetBlack i chosen (by simpa using childBlack) otherTurns
                        (by have decrease := move_measure_lt step active; omega)
                      exact ⟨childCertificate.weaken (by omega)⟩
                    · exact finishReply (white_outside_world world turn inside step)
  exact general (measure s active) g active packs s rfl world white

#print axioms certificate
end GoFormal.RegionComposition
