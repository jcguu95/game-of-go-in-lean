import Tools.Audit.RenderState
import Tools.Audit.Config

/-! Structured complete-state transport. No Lean source is accepted from a
stored payload. Decoded candidate states still undergo independent transition
and initial-position checks before a game theorem can be accepted. -/
namespace GoFormal.Audit.StateData
open Lean
variable {rows cols : Nat}

private def mask (points : Finset (Point rows cols)) : Nat :=
  (Playout.points rows cols).foldl (fun bits p =>
    if p ∈ points then bits + 2 ^ (p.1.val * cols + p.2.val) else bits) 0

private def color : Color → Json
  | .black => toJson "black"
  | .white => toJson "white"

private def board (value : Board rows cols) : Json :=
  Json.mkObj [("black", toJson (mask (value.stones .black))),
    ("white", toJson (mask (value.stones .white)))]

private def snapshot (value : Snapshot rows cols) : Json :=
  Json.mkObj [("board", board value.board), ("toMove", color value.toMove),
    ("stoneMover", value.stoneMover.map color |>.getD Json.null)]

private def phase : Phase → Json
  | .playing => Json.mkObj [("kind", toJson "playing")]
  | .agreement => Json.mkObj [("kind", toJson "agreement")]
  | .finished (.scored margin) => Json.mkObj [("kind", toJson "scored"), ("margin2", toJson margin)]
  | .finished (.resigned loser) => Json.mkObj [("kind", toJson "resigned"), ("loser", color loser)]
  | .finished .draw => Json.mkObj [("kind", toJson "draw")]
  | .finished .noResult => Json.mkObj [("kind", toJson "no-result")]

private def proposal (value : Proposal rows cols) : Json :=
  Json.mkObj [("dead", toJson (mask value.marking.dead)),
    ("neutral", toJson (mask value.marking.neutral)),
    ("acceptedBlack", toJson value.acceptedBlack), ("acceptedWhite", toJson value.acceptedWhite)]

def encode (value : State rows cols) : Json :=
  Json.mkObj [("board", board value.board), ("toMove", color value.toMove),
    ("history", toJson (value.history.map snapshot)),
    ("consecutivePasses", toJson value.consecutivePasses),
    ("blackPrisoners", toJson value.prisoners.black), ("whitePrisoners", toJson value.prisoners.white),
    ("phase", phase value.phase), ("proposal", value.proposal.map proposal |>.getD Json.null)]

private def decodeColor (value : Json) : IO Color := do
  match ← asIO value.getStr? with
  | "black" => return .black
  | "white" => return .white
  | _ => throw (IO.userError "Unknown stone color")

private def decodeMask (rows cols : Nat) (bits : Nat) : IO (Finset (Point rows cols)) := do
  ensure (bits < 2 ^ (rows * cols)) "Point mask outside the board"
  return (Playout.points rows cols).toFinset.filter fun p => bits / 2 ^ (p.1.val * cols + p.2.val) % 2 = 1

private def decodeBoard (rows cols : Nat) (value : Json) : IO (Board rows cols) := do
  let blackBits ← asIO (value.getObjValAs? Nat "black")
  let whiteBits ← asIO (value.getObjValAs? Nat "white")
  let black ← decodeMask rows cols blackBits
  let white ← decodeMask rows cols whiteBits
  ensure (decide (Disjoint black white)) "Overlapping stone colors"
  return fun p => if p ∈ black then some .black else if p ∈ white then some .white else none

private def decodeSnapshot (rows cols : Nat) (value : Json) : IO (Snapshot rows cols) := do
  let board ← decodeBoard rows cols (← asIO (value.getObjVal? "board"))
  let toMove ← decodeColor (← asIO (value.getObjVal? "toMove"))
  let mover ← asIO (value.getObjVal? "stoneMover")
  let stoneMover ← if mover == Json.null then pure none else pure (some (← decodeColor mover))
  return {board, toMove, stoneMover}

private def decodePhase (value : Json) : IO Phase := do
  match ← asIO (value.getObjValAs? String "kind") with
  | "playing" => return .playing
  | "agreement" => return .agreement
  | "scored" => return .finished (.scored (← asIO (value.getObjValAs? Int "margin2")))
  | "resigned" => return .finished (.resigned (← decodeColor (← asIO (value.getObjVal? "loser"))))
  | "draw" => return .finished .draw
  | "no-result" => return .finished .noResult
  | _ => throw (IO.userError "Unknown game phase")

private def decodeProposal (rows cols : Nat) (value : Json) : IO (Option (Proposal rows cols)) := do
  if value == Json.null then return none
  let dead ← decodeMask rows cols (← asIO (value.getObjValAs? Nat "dead"))
  let neutral ← decodeMask rows cols (← asIO (value.getObjValAs? Nat "neutral"))
  let acceptedBlack ← asIO (value.getObjValAs? Bool "acceptedBlack")
  let acceptedWhite ← asIO (value.getObjValAs? Bool "acceptedWhite")
  return some {marking := {dead, neutral}, acceptedBlack, acceptedWhite}

def decode (rows cols : Nat) (value : Json) : IO (State rows cols) := do
  let board ← decodeBoard rows cols (← asIO (value.getObjVal? "board"))
  let toMove ← decodeColor (← asIO (value.getObjVal? "toMove"))
  let history ← (← asIO (value.getObjValAs? (List Json) "history")).mapM (decodeSnapshot rows cols)
  let consecutivePasses ← asIO (value.getObjValAs? Nat "consecutivePasses")
  let black ← asIO (value.getObjValAs? Nat "blackPrisoners")
  let white ← asIO (value.getObjValAs? Nat "whitePrisoners")
  let phase ← decodePhase (← asIO (value.getObjVal? "phase"))
  let proposal ← decodeProposal rows cols (← asIO (value.getObjVal? "proposal"))
  return {board, toMove, history, consecutivePasses, prisoners := {black, white}, phase, proposal}

end GoFormal.Audit.StateData
