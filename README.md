Formalize the rules of Go in Lean and verify the optimal-play results on small boards. We use area scoring, positional superko (PSK), and no suicide; komi is set to the draw value.

| Board | Komi | Status |
|---|---:|---|
| 1×1 | 0 | Complete verification passed |
| 2×2 | 1 | Complete verification passed |
| 3×3 | 9 | Complete verification passed |
| 4×4 | 2 | Complete verification passed |
| 5×5 | 25 | Static leaf witnesses passed; the complete strategy is not yet finished |

Taking 4×4 as an example:

```lean
theorem draw :
    GameResult
      (rules := Rules.areaPskNoSuicide (komi := 2))
      (state := (State.initial : State 4 4))
      (result := .draw) :=
  SquareBoard.draw
```

The 4×4 Black verification used 16 workers and took about 36 minutes; White used 32 workers and took at least 13 hours. Restoring the existing results and completing the final theorem verification took an additional 7 minutes and 18 seconds. Verification uses `native_decide`, accepting trust in Lean's native compilation and execution.

```sh
# Note: downloads dependencies, generates certificates, and verifies them; this may consume substantial computing and storage resources.
lake run audit GoFormal/FourByFourDraw.lean GoFormal.FourByFour.draw
```

**The public command above still needs separate validation; the final 4×4 theorem has actually compiled successfully.**
