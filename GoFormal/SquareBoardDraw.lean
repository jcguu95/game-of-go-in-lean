-- Board size and score are concrete constants emitted from the audit recipe.
import GoFormal.AuditRoot
import GoFormal.AuditWhiteRoot
import GoFormal.KomiStrategy
import GoFormal.GoGameResult

namespace GoFormal.SquareBoard
open ImportedRoots

theorem draw :
    GameResult
      (rules := Rules.areaPskNoSuicide (komi := boardPoints) (by norm_num [boardPoints]))
      (state := (State.initial : State boardSize boardSize))
      (result := .draw) := by
  apply GameResult.draw_of_nonlosing
  · exact BlackCanAvoidLosing.of_compensated_strategy (points := boardPoints)
      audit_root_strategy
  · exact WhiteCanAvoidLosing.of_compensated_bound (points := boardPoints)
      audit_white_bound

#print axioms draw
end GoFormal.SquareBoard
