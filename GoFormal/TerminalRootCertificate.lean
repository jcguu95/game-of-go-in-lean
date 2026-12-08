import GoFormal.RankedDagChecker
import GoFormal.Termination

/-! Complete strategies whose leaves are actual terminal Go positions.
This supports either player and accepts no heuristic cuts. -/
namespace GoFormal.TerminalRootCertificate
variable {rows cols : Nat}

abbrev Node (rows cols : Nat) := GameSpec.RankedDagChecker.Node (Move rows cols) Empty

def checkRoot (winner : Color) (threshold : Int) (nodes : Array (Node rows cols))
    (root : Nat) : Bool :=
  GameSpec.RankedDagChecker.verify (Rules.sanko.playoutBackend rfl rows cols) winner
    (Outcome.ThresholdWin winner threshold) (fun (_ : Empty) (_ : State rows cols) => false)
    nodes State.initial root

theorem root_sound (winner : Color) (threshold : Int) (nodes : Array (Node rows cols))
    (root : Nat) (checked : checkRoot winner threshold nodes root = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate winner
      (Outcome.ThresholdWin winner threshold) (State.initial : State rows cols)
      (State.initial : State rows cols).terminationRank) :=
  GameSpec.RankedDagChecker.verify_sound (Rules.sanko.playoutBackend rfl rows cols) winner
    (Outcome.ThresholdWin winner threshold) (fun (_ : Empty) (_ : State rows cols) => false)
    nodes State.terminationRank State.sanko_step_rank_lt
    (by intro witness; exact Empty.elim witness) State.initial root checked

#print axioms root_sound
end GoFormal.TerminalRootCertificate
