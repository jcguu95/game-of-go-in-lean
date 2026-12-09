# The Game of Go in Lean

Lean proofs of optimal play in small Go boards, with reusable Go semantics,
flexible rule profiles, game-result theory and a reproducible audit entry.
Area scoring, positional superko and no suicide are used below; komi is chosen
so that optimal play yields a draw.

| Board | Komi | Verification status |
|---|---:|---|
| 1×1 | 0 | Complete incremental audit passed |
| 2×2 | 1 | Complete incremental audit passed |
| 3×3 | 9 | Complete incremental audit passed |
| 4×4 | 2 | Complete audit not yet accepted |
| 5×5 | 25 | In progress: all 12,203,146 static leaf witnesses checked; complete root/final audit not yet run |

The accepted 1×1–3×3 runs checked the generated strategy certificates, their
leaves, the final unconditional theorem and its printed axioms. They used
`native_decide`, with Lean's native compilation/evaluation trust. This project
does not yet claim a fully checked 5×5 theorem.
The incremental public entry has also passed complete 1×1–3×3 audits, including
leaf proofs, exact-history node obligations, the unconditional theorem and its
axiom audit. The 4×4 incremental audit is being tested.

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

On a Linux x86-64 OD server with warm dependency caches, two independent workers
and two threads per proof child, the incremental 1×1, 2×2 and 3×3 audits took
**77.2, 100.7 and 215.4 seconds**. Their workspaces used about **254–263 MiB of
allocated disk**, excluding the shared package cache, toolchains and proof store.
Sampled aggregate process RSS was about **0.66–0.67 GiB**; this sums the process
tree and can count shared pages twice or miss short peaks. These are warm-cache
measurements, not first-install estimates. First setup requires Lean/Elan, Git,
Rustup, a native C/C++ compiler, pinned Mathlib packages/cache and Linux
`prlimit`, potentially downloading several GiB. Full 4×4 and 5×5 resource
requirements remain unmeasured.

The controller, importer, checkers, progress display and checkpoint handling
are Lean; the untrusted search/certificate producer is the pinned
[Sanko](https://github.com/cookiephone/sanko) Rust submodule.
No generated trees or leaf data are stored in this repository. Clone using
`git clone --recurse-submodules`. Ordinary `lake build` builds reusable theory
and a conditional result, without launching the full audit.

Append `--plan` for a plan or `--status` to inspect retained evidence.
The incremental batch/prefix mechanism currently targets 1×1–4×4; the legacy
5×5 full checker has not yet been migrated or accepted.
Stop with Ctrl+C and repeat the audit command to reuse completed proof batches;
an unfinished proof batch restarts. Exact-state expansion saves and independently
rechecks its candidate prefix; a real SIGINT/resume test completed the 1×1 theorem.
Rust search before complete certificate export still restarts. `--batch-units` controls
proof and expansion checkpoint granularity. `--workers` selects independent proof children and
`--jobs` selects threads per child; speedup and total RAM must be measured.
`--proof-store PATH` retains dependency-bound compiled proof bundles in shared
storage; two-host assembly, overlap deduplication and damaged/missing bundle
rebuilding have passed public-entry tests. Use a normal filesystem for
`--work-dir` when the shared store cannot support Lean's package-cache symlinks.
`--proof-storage temporary` keeps checkpoints during the run, then discards
generated local proof modules after complete acceptance; later imports or resume
rebuild them. A complete 1×1 temporary-mode audit and identical-command rebuild
[passed twice](evidence/incremental-temporary-full-v71.json).
The default `retain` keeps those modules. An explicitly selected
shared proof store is separate and keeps its bundles; retained sizes can be large.
`--memory-gib` limits each child's virtual address space on Linux, not aggregate
RAM. `--disk-gib` bounds the local workspace; `--hours 0` leaves the time unlimited.

`--input-catalog PATH` optionally retrieves frozen Rust output from local/shared
storage or `--fetch-command`. These bytes remain untrusted: every Lean leaf/node
check and final theorem audit still runs. This route's transport/rejection tests
and complete public 1×1–3×3 audits passed. The frozen-input runs took approximately
41, 75 and 391 seconds with warm caches; their 3×3 strategy differs from the
earlier measurements above. An existing SDK can replace
Elan only after its pinned Lean release/commit and Lake version are verified.

Related work: Kharma and Schintke's
[*Solving Go under Positional Superko: Sound Proof Transfer and New Board Values*](https://arxiv.org/abs/2610.29414)
reports a **5×6 value of 4** under these scoring/repetition rules and leaves
**6×6 unsolved**. Those are external solver results, not Lean results of this project.

[Audit details](docs/ReproducibleFullAudit.md) ·
[Incremental small-board measurement evidence](evidence/incremental-small-board-audits.json) ·
[Public frozen-input audit evidence](evidence/incremental-public-entry-v51.json)

The latest clean-checkout regression passed all three complete public audits in
**115.6, 132.6 and 394.9 seconds**, using frozen Rust inputs and warm dependencies.
It also verified final progress and retained generated proof/data sizes of
**0.34, 3.37 and 11.47 MiB**; these exclude dependency caches and producer inputs.
[Verified report](evidence/incremental-fresh-clone-v69.json).
Before retaining each compiled proof bundle, the controller prints its measured
size and a phase-only extrapolation; this is not a full-audit upper bound.
