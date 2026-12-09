# Auditing the named 5×5 theorem

The incremental 1×1–4×4 route is described in
[IncrementalAuditDesign.md](IncrementalAuditDesign.md). Complete 1×1–3×3
audits passed in a clean checkout of the latest storage/progress implementation;
see [the verified report](../evidence/incremental-fresh-clone-v69.json).
4×4 remains unaccepted. Actual public-entry SIGINT/resume, two-host proof
assembly, overlap deduplication, and damaged/missing bundle rebuilding passed
the tests linked in [IncrementalAuditDesign.md](IncrementalAuditDesign.md). The legacy 5×5 route below has not been migrated to the new prefix and
proof-batch mechanism, and has not completed a full audit.

The entry is a project-defined Lake script:

```sh
# WARNING: generates large certificates; substantial CPU/RAM/disk and several days or longer may be needed.
lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw
```

`draw` is the declaration name; `GoFormal.FiveByFive` is its namespace. This
command generates the missing `GoFormal.AuditRoot` dependency outside the
checkout, checks its leaves and root, compiles the checked-in final theorem,
and checks its printed axioms. The same recipe supports `OneByOne.draw`,
`TwoByTwo.draw`, `ThreeByThree.draw` and `FourByFour.draw`, in their corresponding `*Draw.lean` files.
Other file/theorem pairs are rejected. Board size comes from the selected theorem;
there is no public `--size` option.
Ordinary `lake build` builds reusable theory and the conditional result; it
does not generate a full certificate. `#check` and `#print axioms` inspect
available declarations and do not themselves launch certificate generation.

The audit controller, SHA-256 implementation, JSON importer, source emitter,
progress display and checkpoint handling are Lean code in `Tools/Audit/`.
Python is not part of this audit entry. The external game algorithm is the
pinned Rust producer. Git, rustup, elan and Linux `prlimit` provide source,
toolchain and process management; install those tools before running.
Lake may bootstrap its own Lean toolchain and package dependencies first.

## Dependencies

- **Lean/Elan and Lake:** use the complete pinned Lean distribution, not only
  the `lean` and `lake` binaries. Its headers and native libraries are needed
  to compile the audit executable and evaluate `native_decide` obligations.
  On Linux these include `libc++`, `libc++abi` and `libuv`.
- **Native compiler/linker:** Lean generates native code for the controller
  and accepted native proof evaluations. Keep the toolchain's bundled support
  files available to its compiler/linker; a stripped SDK can elaborate Lean
  modules yet fail when linking the executable.
- **Mathlib:** Lake resolves the pinned source packages and prepares compiled
  dependencies. A cold installation can download several GiB; an existing
  compatible compiled cache avoids repeating this work.
- **Git and Rustup:** Git obtains the pinned producer; Rustup supplies Rust
  1.89.0 for compiling it. Rust produces candidate data, which Lean then checks.
- **Linux `prlimit`:** enforces the configured per-process address-space limit.
  macOS runs without this hard limit and reports that explicitly.

These tools prepare and execute the proof pipeline. Python is not a dependency
of `lake run audit`. Dependency setup time is separate from game search and
proof-checking time; a setup or linking failure is not a passed theorem.

An existing SDK can supply Lean/Lake when Elan is absent only after verifying
the pinned Lean release and commit and the Lake release. An explicitly selected
`--input-catalog PATH` can supply frozen Rust output without recompiling its
producer. The catalog declares `version: 1`, the complete `pin` from AUDIT.json,
`size`, `points`, and `black`/`white` descriptors with `name`, `sha256`, and
`bytes`. Files are retrieved beside the catalog or through `--fetch-command`.
These remain untrusted inputs: all Lean leaf/node checks, final theorem assembly,
and axiom checks still run. Wrong contexts or damaged input fail rather than
being accepted. Catalog transport/rejection tests passed; integration status is
tracked separately in the incremental audit evidence.

**The complete 5×5 audit has not been run.** All 12,203,146 static
leaf witnesses from the completed campaign were checked, but that campaign
trusted external root coverage. The written unconditional theorem still needs
its generated concrete root dependency to be accepted. The already accepted
`draw_of_verified_strategy` theorem retains its explicit strategy premise.
No `axiom` or `sorry` fills that missing concrete dependency.

## Planning and resource limits

Append `--plan` to inspect the plan without running the producer or checking
generated game proofs. The first invocation can still compile the small Lean
audit executable and bootstrap Lake dependencies.

```sh
lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw \
  --jobs 32 --memory-gib 256 --disk-gib 500 --hours 168 \
  --work-dir "$HOME/.cache/go-formal/audit-5x5" --plan
```

Remove `--plan` to run. Explicit options override `GO_FORMAL_AUDIT_WORK_DIR`,
`GO_FORMAL_AUDIT_JOBS`, `GO_FORMAL_AUDIT_MEMORY_GIB`,
`GO_FORMAL_AUDIT_DISK_GIB` and `GO_FORMAL_AUDIT_HOURS`.
`--search-nodes` and `--export-nodes` set producer limits. The workspace must
be outside the repository and cannot contain the repository.

Plan initially for a Linux x86-64 server with 32–64 cores, 256–512 GiB RAM
(512 GiB preferred) and about 500 GiB free SSD/NVMe space. These are planning
budgets, not measured requirements for the new complete route. One historical
64-thread producer/export run took 32.2 minutes, peaked at 203.0 GiB child RSS,
and wrote 16.55 GiB JSON. That run used a central-opening prefix and a different
exporter patch; it is not a timing of the new empty-board audit.

Full elapsed time and peak RAM/disk remain unmeasured. Allow several days or
longer; seven days is not a verified upper bound. `--hours 168` is an abort
limit, not an ETA. `--jobs` is a thread budget passed to Rust and Lean, not a
count of independent proof workers. The large proof module elaborates
sequentially, so more cores do not guarantee linear speedup.

On Linux, `--memory-gib` limits each child process's address space through `prlimit`,
not aggregate host RAM. `--disk-gib` counts logical workspace bytes, excluding
tool-manager caches, and is checked between stages and on 30-second
heartbeats. Limits can be exceeded between observations. The JSON is parsed
in a resource-limited Lean child; emitted source is written incrementally,
but the entire parsed JSON remains in memory. Its peak memory is unmeasured.

## Source and proof pipeline

`vendor/sanko` is a Git submodule pinned to
`f5c657d7d6d551c493b719cc6eafe5c0a8ce21e8`. The manifest
`tools/sanko/AUDIT.json` also pins the exporter patch, Rust 1.89.0, Lean
4.37.0-rc1 and Mathlib revision. Initialize with
`git submodule update --init --recursive`, or let audit initialize the Rust
submodule. Audit verifies the revision and requires that submodule to be clean.
It applies the exporter patch to a separate producer checkout in the external
workspace. Producer verdicts remain untrusted.

The phases are:

1. Prepare pinned producer and Lean checker dependencies.
2. Generate a complete empty-board strategy and static witnesses. Bounded
   incomplete or malformed output is rejected, never converted to success.
3. Parse its structure and emit concrete Lean data and checker obligations.
4. Compile leaf checks, then the root check and `root_sound` application.
5. Compile `GoFormal.FiveByFive.draw`, combining the strategy with komi transfer
   and the independent White area bound, then inspect its axioms.

Only the last successful phase writes `audit-report.json` with `status: passed`.
Neither a producer verdict, a progress marker, a conditional theorem nor an
output hash substitutes for the accepted final proof. This project accepts
`native_decide`; its native evaluation/compiler/runtime trust is visible in
the final axiom audit. `--mode kernel` emits `decide +kernel` obligations instead;
its performance on the full certificate is unmeasured. The final axiom list
rejects `sorryAx` and unexpected assumptions.

## Progress, stop and resume

The terminal displays UTC timestamps and an emoji progress tree. Once import
has counted the generated data it announces exact stored nodes and leaf
witnesses. Leaf declaration positions are logged every 256 declarations;
terminal counters are throttled to 30 seconds. Leaf percentage and extrapolated
ETA refer only to declaration processing. They are not full-audit estimates or
proof acceptance. Phase transitions and failures are shown immediately.

With the pinned Lean 4.37 toolchain, successful `native_decide` evaluations
appear as individual `..._native.native_decide.ax_N` entries in `#print axioms`.
The audit retains these names and permits only the emitted root-check and
in-range leaf-check obligations when native mode is selected. Unknown assumptions
and `sorryAx` are rejected. This is the project's explicitly accepted native
evaluation/compiler trust; it is not concealed as an axiom-free kernel reduction.

Node-array loading is identified separately from root checking. During the
recursive root check the stored-node count is visible, but context-dependent
visit totals, percentage and ETA are **unknown**. The existing checker provides
no internal counter or checkpoint for this single native computation.

Stop with **Ctrl+C** in the foreground terminal. Lake, the Lean controller and
its children share the terminal process group, so the interrupt reaches them
and returns the prompt. Completed receipts and logs remain. This implementation
does not promise equivalent cleanup for SIGTERM sent only to the controller,
an uncatchable kill, detached execution or a lost machine; check surviving
processes before resuming in those cases.

```sh
lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw --status
```

Use the same workspace. Status checks its lock and saved input/output/source
identities; hashing large files can take time. It does not start game search or
manufacture a proof. Repeat the original command to resume. Completed stages
are reused only when exact commands, inputs, controller sources, pins, limits
and output hashes match. Setup commands can run again. The interrupted stage
restarts, including a whole interrupted root check; arbitrary-node resume and
multi-machine proof distribution are not implemented.

The proof consists of several `.olean` files. `AuditRoot.olean` may be large;
`FiveByFiveDraw.olean` contains the small final assembly. Retain their exact
dependency artifacts, sources and report together. A lone final `.olean`, a
success message or hashes of deleted data do not preserve the complete proof.
The generated certificates and artifacts belong outside git, including in
persistent storage selected through `--work-dir`.

## Validation boundary

Controller compilation and small metadata/interface tests are run on OD.
They cover SHA-256 vectors, JSON rejection, source emission, resource parsing,
checkpoint invalidation, workspace locking, honest progress and axiom-list
rejection. The Lake dispatch is tested in an isolated checkout with Mathlib
fetching omitted. Those tests do not establish full dependency bootstrapping,
production-size generation, root-check performance or an accepted unconditional
5×5 theorem. The expensive complete 5×5 route remains unrun.

The small-board measurement evidence is in [evidence/small-board-audits.json](../evidence/small-board-audits.json). Complete 5×5 execution remains unrun.


## Small-board end-to-end validation

The theorem statements have the same shape, with board size and komi as the
only changes: 1×1 uses komi 0, 2×2 uses komi 1, 3×3 uses komi 9, 4×4 uses komi 2 and 5×5 uses komi 25.
All invoke `SquareBoard.draw`. For 1×1, 2×2 and 4×4 the audit generates and checks
both Black and White strategy certificates. For 3×3 and 5×5 White's upper bound
comes from the proved area bound. White certificates allow terminal leaves only.

```sh
lake run audit GoFormal/OneByOneDraw.lean GoFormal.OneByOne.draw --work-dir /tmp/go-audit-1
lake run audit GoFormal/TwoByTwoDraw.lean GoFormal.TwoByTwo.draw --work-dir /tmp/go-audit-2
lake run audit GoFormal/ThreeByThreeDraw.lean GoFormal.ThreeByThree.draw --work-dir /tmp/go-audit-3
```

Complete 1×1, 2×2 and 3×3 audits passed their final artifact and axiom checks.
The 4×4 complete audit is being tested; 5×5 complete execution remains unrun. Use a checkout under `/tmp` if all build
artifacts must also stay there. Set `ELAN_HOME`, `RUSTUP_HOME`, `CARGO_HOME`,
`MATHLIB_CACHE_DIR` and `XDG_CACHE_HOME` under `/tmp` for tool/cache downloads.
On macOS the audit cannot enforce an address-space cap and prints that limitation;
the requested memory value is not a hard guarantee. Use a small thread budget.
