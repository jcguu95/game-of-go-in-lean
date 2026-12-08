import GoFormal.RankedDagChecker
import GoFormal.RegionLeaf

/-! Complete raw root certificates. Every dependency is replayed under actual
Sanko moves/history; static cuts invoke their proved full Go continuations. -/
namespace GoFormal.SankoRootCertificate
variable {rows cols : Nat}

inductive Cut (rows cols : Nat) where
  | pure (witness : PureEyeLeaf.Witness rows cols)
  | regions (witness : RegionLeaf.Witness rows cols)
  | preparedPure (witness : PureEyeLeaf.Witness rows cols) (valid : witness.Valid)
  | preparedRegions (witness : RegionLeaf.Witness rows cols) (valid : witness.pure.Valid)
      (localChecked : witness.localChecks = true)
  | provedRegions (witness : RegionLeaf.Witness rows cols) (valid : witness.pure.Valid)
      (localStrategies : witness.LocalStrategies)

abbrev Node (rows cols : Nat) := GameSpec.RankedDagChecker.Node (Move rows cols) (Cut rows cols)

def cutCheck (komi2 : Int) : Cut rows cols → State rows cols → Bool
  | .pure witness, s => PureEyeLeaf.check witness .black komi2 s
  | .regions witness, s => RegionLeaf.check witness komi2 s
  | .preparedPure witness valid, s =>
      decide (PureEyeLeaf.Conditions (witness.geometry valid) .black komi2 s)
  | .preparedRegions witness valid _, s =>
      decide (RegionLeaf.Conditions witness (witness.pure.geometry valid) komi2 s)
  | .provedRegions witness valid _, s =>
      decide (RegionLeaf.Conditions witness (witness.pure.geometry valid) komi2 s)

theorem cut_sound (komi2 : Int) (witness : Cut rows cols) (s : State rows cols)
    (checked : cutCheck komi2 witness s = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) := by
  cases witness with
  | pure witness => exact PureEyeLeaf.check_sound witness .black komi2 s checked
  | regions witness => exact RegionLeaf.check_sound witness komi2 s checked
  | preparedPure witness valid =>
      have conditions : PureEyeLeaf.Conditions (witness.geometry valid) .black komi2 s :=
        of_decide_eq_true checked
      have rawChecked : PureEyeLeaf.check witness .black komi2 s = true := by
        simp [PureEyeLeaf.check, valid, conditions]
      exact PureEyeLeaf.check_sound witness .black komi2 s rawChecked
  | preparedRegions witness valid localChecked =>
      have conditions : RegionLeaf.Conditions witness (witness.pure.geometry valid) komi2 s :=
        of_decide_eq_true checked
      exact RegionLeaf.check_sound witness komi2 s
        (RegionLeaf.check_eq_true witness komi2 s valid conditions localChecked)
  | provedRegions witness valid localStrategies =>
      exact RegionLeaf.conditions_sound witness komi2 s valid (of_decide_eq_true checked) localStrategies

def check (komi2 : Int) (nodes : Array (Node rows cols)) (s : State rows cols) (root : Nat) : Bool :=
  GameSpec.RankedDagChecker.verify (Rules.sanko.playoutBackend rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) (cutCheck komi2) nodes s root

theorem check_sound (komi2 : Int) (nodes : Array (Node rows cols)) (s : State rows cols) (root : Nat)
    (checked : check komi2 nodes s root = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) s s.terminationRank) :=
  GameSpec.RankedDagChecker.verify_sound (Rules.sanko.playoutBackend rfl rows cols) .black
    (Outcome.ThresholdWin .black komi2) (cutCheck komi2) nodes
    State.terminationRank State.sanko_step_rank_lt (cut_sound komi2) s root checked

def checkRoot (komi2 : Int) (nodes : Array (Node rows cols)) (root : Nat) : Bool :=
  check komi2 nodes State.initial root

theorem root_sound (komi2 : Int) (nodes : Array (Node rows cols)) (root : Nat)
    (checked : checkRoot komi2 nodes root = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate .black
      (Outcome.ThresholdWin .black komi2) (State.initial : State rows cols)
      (State.initial : State rows cols).terminationRank) :=
  check_sound komi2 nodes State.initial root checked

#print axioms check_sound
#print axioms root_sound
end GoFormal.SankoRootCertificate
