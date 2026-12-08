-- Generated from SHA256 7dc873d6d0e045a08b8ced840450ce46f1d5664d3edb5f7be7668085be477957.
-- Data has no authority until each checked theorem compiles.
import GoFormal.PlayoutBackend
import GoFormal.DagChecker

namespace GoFormal.ImportedCertificates

private abbrev one_one_black_backend := Rules.sanko.playoutBackend rfl 1 1
def one_one_black_nodes : Array (GameSpec.DagNode (Move 1 1)) :=
  #[.leaf,
    .respond [0, 0],
    .choose .pass [1]]
theorem one_one_black_checked : GameSpec.DagChecker.verify one_one_black_backend .black
    (Outcome.ThresholdWin .black (-1)) one_one_black_nodes
    (State.initial : State 1 1) 2 = true := by decide
theorem one_one_black_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 1).Certificate
    .black (Outcome.ThresholdWin .black (-1))
    (State.initial : State 1 1) one_one_black_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_one_black_backend .black _ one_one_black_nodes _
    2 one_one_black_checked
#print axioms one_one_black_strategy

private abbrev one_one_white_backend := Rules.sanko.playoutBackend rfl 1 1
def one_one_white_nodes : Array (GameSpec.DagNode (Move 1 1)) :=
  #[.leaf,
    .choose .pass [0],
    .respond [1, 0]]
theorem one_one_white_checked : GameSpec.DagChecker.verify one_one_white_backend .white
    (Outcome.ThresholdWin .white (1)) one_one_white_nodes
    (State.initial : State 1 1) 2 = true := by decide
theorem one_one_white_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 1).Certificate
    .white (Outcome.ThresholdWin .white (1))
    (State.initial : State 1 1) one_one_white_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_one_white_backend .white _ one_one_white_nodes _
    2 one_one_white_checked
#print axioms one_one_white_strategy

private abbrev one_two_black_backend := Rules.sanko.playoutBackend rfl 1 2
def one_two_black_nodes : Array (GameSpec.DagNode (Move 1 2)) :=
  #[.leaf,
    .choose .pass [0],
    .respond [1, 0],
    .choose (.place (0, 1)) [2],
    .choose (.place (0, 0)) [2],
    .respond [0, 0, 3, 4],
    .choose .pass [5]]
theorem one_two_black_checked : GameSpec.DagChecker.verify one_two_black_backend .black
    (Outcome.ThresholdWin .black (-1)) one_two_black_nodes
    (State.initial : State 1 2) 6 = true := by decide
theorem one_two_black_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 2).Certificate
    .black (Outcome.ThresholdWin .black (-1))
    (State.initial : State 1 2) one_two_black_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_two_black_backend .black _ one_two_black_nodes _
    6 one_two_black_checked
#print axioms one_two_black_strategy

private abbrev one_two_white_backend := Rules.sanko.playoutBackend rfl 1 2
def one_two_white_nodes : Array (GameSpec.DagNode (Move 1 2)) :=
  #[.leaf,
    .choose .pass [0],
    .respond [1, 0],
    .choose (.place (0, 1)) [2],
    .choose (.place (0, 0)) [2],
    .respond [1, 0, 3, 4]]
theorem one_two_white_checked : GameSpec.DagChecker.verify one_two_white_backend .white
    (Outcome.ThresholdWin .white (1)) one_two_white_nodes
    (State.initial : State 1 2) 5 = true := by decide
theorem one_two_white_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 2).Certificate
    .white (Outcome.ThresholdWin .white (1))
    (State.initial : State 1 2) one_two_white_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_two_white_backend .white _ one_two_white_nodes _
    5 one_two_white_checked
#print axioms one_two_white_strategy

private abbrev one_three_black_backend := Rules.sanko.playoutBackend rfl 1 3
def one_three_black_nodes : Array (GameSpec.DagNode (Move 1 3)) :=
  #[.leaf,
    .choose .pass [0],
    .respond [1, 0],
    .choose (.place (0, 1)) [2]]
theorem one_three_black_checked : GameSpec.DagChecker.verify one_three_black_backend .black
    (Outcome.ThresholdWin .black (5)) one_three_black_nodes
    (State.initial : State 1 3) 3 = true := by decide
theorem one_three_black_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 3).Certificate
    .black (Outcome.ThresholdWin .black (5))
    (State.initial : State 1 3) one_three_black_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_three_black_backend .black _ one_three_black_nodes _
    3 one_three_black_checked
#print axioms one_three_black_strategy

private abbrev one_three_white_backend := Rules.sanko.playoutBackend rfl 1 3
def one_three_white_nodes : Array (GameSpec.DagNode (Move 1 3)) :=
  #[.leaf,
    .choose .pass [0],
    .respond [0, 0],
    .choose .pass [2],
    .respond [0, 0, 3, 3],
    .choose .pass [4],
    .respond [1, 0, 5, 5, 5]]
theorem one_three_white_checked : GameSpec.DagChecker.verify one_three_white_backend .white
    (Outcome.ThresholdWin .white (7)) one_three_white_nodes
    (State.initial : State 1 3) 6 = true := by decide
theorem one_three_white_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 3).Certificate
    .white (Outcome.ThresholdWin .white (7))
    (State.initial : State 1 3) one_three_white_nodes.size) :=
  GameSpec.DagChecker.verify_sound one_three_white_backend .white _ one_three_white_nodes _
    6 one_three_white_checked
#print axioms one_three_white_strategy

end GoFormal.ImportedCertificates
