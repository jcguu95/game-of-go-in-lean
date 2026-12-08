import GoFormal.StrategyBounds

/-! Optimal-play results for arbitrary two-player games. Neither Go boards,
numeric scores, deterministic transitions nor strict alternation are required.
Certificates explicitly guarantee termination; not every game has a result.
-/
namespace GoFormal

inductive Verdict where
  | win (player : Color)
  | draw
  deriving DecidableEq, Repr

universe u v w

/-- Interpret terminal results without requiring a numerical score. Missing or
unresolved results need not belong to any of the three classes. -/
structure ResultModel (Result : Type w) where
  won : Color → Result → Prop
  drawn : Result → Prop
  exclusive : ∀ result, won .black result → won .white result → False
  win_not_draw : ∀ player result, won player result → drawn result → False

def ResultModel.nonlosing {Result : Type w} (model : ResultModel Result)
    (player : Color) (result : Result) : Prop :=
  model.won player result ∨ model.drawn result

namespace GameSpec

/-- A win means that player can force a win. A draw means each player can
avoid losing, not that every possible play ends in a draw. -/
def GameResult (game : GameSpec.{u,v,w}) (model : ResultModel game.Result)
    (state : game.State) : Verdict → Prop
  | .win player => ∃ rank, Nonempty (game.Certificate player (model.won player) state rank)
  | .draw =>
      (∃ rank, Nonempty (game.Certificate .black (model.nonlosing .black) state rank)) ∧
      (∃ rank, Nonempty (game.Certificate .white (model.nonlosing .white) state rank))

/-- Weaken the terminal objective while preserving every strategy choice and
every opponent/environment response. -/
noncomputable def Certificate.relax_goal {game : GameSpec.{u,v,w}} {player : Color}
    {source target : game.Result → Prop} {state rank}
    (certificate : game.Certificate player source state rank)
    (implies : ∀ result, source result → target result) :
    game.Certificate player target state rank := by
  induction certificate with
  | stop terminal hasResult good =>
      exact .stop terminal hasResult (fun result actual => implies result (good result actual))
  | choose owner action enabled next ih => exact .choose owner action enabled ih
  | respond owner enabled next ih => exact .respond owner enabled ih

/-- When both players use their nonlosing strategies, some common terminal
result is a draw. This is a theorem, not an assumed determinacy axiom. -/
theorem GameResult.draw_has_drawn_result {game : GameSpec.{u,v,w}}
    {model : ResultModel game.Result} {state : game.State}
    (draw : GameResult game model state .draw) :
    ∃ terminal result, game.ResultAt terminal result ∧ model.drawn result := by
  obtain ⟨_, ⟨black⟩⟩ := draw.1
  obtain ⟨_, ⟨white⟩⟩ := draw.2
  obtain ⟨terminal, result, actual, lower, upper⟩ :=
    black.compatible game (by decide) white
  rcases lower with won | drawn
  · rcases upper with lost | drawn
    · exact False.elim (model.exclusive result won lost)
    · exact ⟨terminal, result, actual, drawn⟩
  · exact ⟨terminal, result, actual, drawn⟩

#print axioms GameResult
#print axioms Certificate.relax_goal
#print axioms GameResult.draw_has_drawn_result
end GameSpec
end GoFormal
