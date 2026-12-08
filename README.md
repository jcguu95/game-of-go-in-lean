# The Game of Go in Lean

Lean proofs of optimal play in small Go boards, with reusable Go semantics,
flexible rule profiles, game-result theory and a reproducible audit entry.
Area scoring, positional superko and no suicide are used below; komi is chosen
so that optimal play yields a draw.

| Board | Komi | Verification status |
|---|---:|---|
| 1×1 | 0 | Complete audit passed |
| 2×2 | 1 | Complete audit passed |
| 3×3 | 9 | Complete audit passed |
| 4×4 | 2 | In progress: complete audit being tested |
| 5×5 | 25 | In progress: all 12,203,146 static leaf witnesses checked; complete root/final audit not yet run |

The accepted 1×1–3×3 runs checked the generated strategy certificates, their
leaves, the final unconditional theorem and its printed axioms. They used
`native_decide`, with Lean's native compilation/evaluation trust. This project
does not yet claim a fully checked 5×5 theorem.

All final theorems have the same shape; only board size, komi and namespace change:

```lean
theorem draw :
    GameResult
      (rules := Rules.areaPskNoSuicide (komi := 25))
      (state := (State.initial : State 5 5))
      (result := .draw) :=
  SquareBoard.draw
```

```sh
# WARNING: generates certificates and can use substantial CPU/RAM/disk; 5×5 full runtime is unmeasured.
lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw
```

For a completed small example, use
`lake run audit GoFormal/ThreeByThreeDraw.lean GoFormal.ThreeByThree.draw`.
Use the corresponding `OneByOne`, `TwoByTwo` or `FourByFour` file and theorem
for another board. The selected theorem determines the board size.

On a Linux x86-64 OD server, with existing dependency caches and a four-thread
budget, complete 1×1, 2×2 and 3×3 audits took **69.0, 41.7 and 68.1 seconds**;
sampled peak aggregate process RSS was **4.03, 3.95 and 4.09 GiB** respectively.
These are warm-cache measurements, not first-install estimates. First setup
requires a complete Lean/Elan toolchain, Git, Rustup, a native C/C++ compiler
and pinned Mathlib packages/cache, potentially downloading several GiB.
Linux also needs `prlimit`. Full 5×5 resource requirements remain unmeasured.

The controller, importer, checkers, progress display and checkpoint handling
are Lean; the untrusted search/certificate producer is the pinned
[Sanko](https://github.com/cookiephone/sanko) Rust submodule.
No generated trees or leaf data are stored in this repository. Clone using
`git clone --recurse-submodules`. Ordinary `lake build` builds reusable theory
and a conditional result, without launching the full audit.

Append `--plan` for a plan or `--status` to inspect retained evidence.
Stop with Ctrl+C and repeat the audit command to reuse completed stages;
the interrupted stage restarts. Use `--jobs`, `--memory-gib`, `--disk-gib`,
`--hours` and `--work-dir` to configure resources and external storage.

Related work: Kharma and Schintke's
[*Solving Go under Positional Superko: Sound Proof Transfer and New Board Values*](https://arxiv.org/abs/2610.29414)
reports a **5×6 value of 4** under these scoring/repetition rules and leaves
**6×6 unsolved**. Those are external solver results, not Lean results of this project.

[Audit details](docs/ReproducibleFullAudit.md) ·
[Small-board measurement evidence](evidence/small-board-audits.json)
