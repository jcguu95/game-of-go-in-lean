# Incremental audit implementation

This is an implementation design and status record. The acceptance target remains a complete audit of the final
1×1, 2×2, 3×3 and 4×4 theorems through the public `lake run audit FILE THEOREM`
entry. The incremental public entry passed 1×1–3×3 on 26287.od in
`verify-incremental-v28`; 4×4 remains under test. Real public-entry interruption/resume and two-host 1×1 assembly have passed.
A fresh clone of implementation commit `69c727b` passed all three complete
public audits using frozen Rust inputs, including final theorem/axiom checks,
storage reports, and terminal progress. See
[the verified v69 report](../evidence/incremental-fresh-clone-v69.json).
Complete 4×4 acceptance remains incomplete.

The implementation history below records earlier test boundaries. For current
public-entry acceptance, see the evidence-linked sections at the end of this
document and the v69 report above; earlier pending statements are historical.

## Proof boundary

A leaf lemma proves the local mathematical assertion independently of its use in
a particular position. A node obligation checks the legal move, opponent-response
coverage, actual history constraints, and applicability of its continuations.
The final Lean theorem combines these obligations. Producer output, a hash, and
a JSON success receipt are not proofs of these assertions.

`GoFormal/UnitDagChecker.lean` implements an exact-state alternative: a unit
contains a state and its recipe, every continuation must match the complete
actual successor state, and references must go to lower indices. `all_sound`
constructs a game certificate from all accepted obligations; `ranges_valid`
combines independent range equalities using a coverage proof. `prefix_valid`
also accepts a compact chain of independently checked contiguous ranges. These theorems and
a complete two-state native-checked example have compiled on 26287.od, with no
`sorryAx` in their axiom reports. This avoids recursive rechecking inside each obligation, but generating
all exact-history contexts might be expensive.

The existing guarded-frame alternative in `SankoCheckedFrameRows.lean` shares a
strategy across histories satisfying an explicit history contract. It already
has a row soundness theorem and prefix composition via `CheckedChunks.lean`.
Its current adapter specializes to Black. The implementation may use this
alternative if measurements justify it, but must also support White where a
nontrivial White strategy is needed, including 4×4.

## Packed storage

`Tools/Audit/Units.lean` is a bounded storage layer, not a game checker. Its binary
format is:

- Eight ASCII bytes `GOAUDIT1`.
- For each record, an unsigned 64-bit little-endian payload length followed by
  exactly that many opaque payload bytes.
- One JSON index per pack, containing context, whole-file digest, size, and each
  record's kind, identity, offset and length. There is no file per node.

A unit identity is `kind:SHA256(context + newline + kind + newline + payload)`.
The context must bind rules, checker version and source identity. The canonical
payload must include every semantic condition used by the unit, including its
history or guarded-history contract. A board alone is insufficient. Resources,
worker count and host name do not change this identity.

A pack filename also binds context, so identical payload bytes under different
rules cannot overwrite the same index. Readers check the full digest, all lengths,
positions, individual identities, duplicate records and trailing bytes. Both the
binary file and index have configurable size bounds. Data is committed before
an atomic index rename; an incomplete write has no index commit marker.

A global immutable manifest fixes unit order and provenance. Partition `p` of `n`
selects indices satisfying `index % n = p`; explicit unit IDs can further restrict
that selection. The manifest identity must match the assignment. Merging indexes
retains the pack location and deduplicates identical content IDs. These routines
have compiled and their corruption, duplicate identity, explicit assignment,
cross-pack partition and round-trip tests have passed on 26287.od. Integration
with the complete Go audit is pending.

## Proof artifacts and resume

Checkpoint granularity is a bounded proof batch, not a disk write per node.
Progress updates and durable commits have separate cadences. The initial target
is about 10–30 seconds of checking per batch; 500–1000 obligations is a starting
point to measure, not a fixed size or promised running time. A successful batch
commits its proof artifacts and then its evidence manifest. An interrupted batch
is unaccepted and may need to be repeated; earlier committed batches survive.
Batch startup, import, checking, hashing and saving costs must be measured
separately before adjusting the size. `--batch-units` selects the bound; the
default is 500. The public integration passed 1×1–3×3; 4×4 remains under test.

Each small proof batch must produce an actual Lean acceptance theorem, and save
its dependency-bound artifact set immediately. Checkpoint records only locate
that evidence. A final assembly must import and check the proof dependencies;
plain successful runtime records cannot discharge its hypotheses.

Persistent mode retains the needed `.olean` and associated native artifacts.
Ephemeral mode may discard them after a successful audit, but a later assembly or
resume must explicitly rebuild missing proof artifacts. This is a storage choice,
not a different mathematical acceptance criterion. Custom fetch retrieves the
same identified artifact set and applies the same checks as local storage.

`Batches.lean` compiles and commits a bounded proof module at a time. Its tests
have passed for reuse, damaged artifact reconstruction and preserving an earlier
proof after a later false theorem fails. `Emit.lean` now has separate shared data,
leaf-group and raw-root emitters; these passed the full
1×1–3×3 Go audits. `ExpandUnits.lean` and `RenderState.lean` supply untrusted conversion;
`Fetch.lean` supplies bounded local/shared/custom retrieval. Exact-state expansion
and intentional cache-collision tests have passed. Local/shared/custom transport,
damaged cache rebuilding, and complete rendered-state round-trip tests have also
passed. `BatchPipeline.lean` now connects leaf groups, exact-state node ranges and
final strategy assembly to the 1×1–4×4 public route; this integration passed the public
end-to-end 1×1–3×3 tests in verify-incremental-v28. The complete Go 1×1 fixture has passed:
Black and White each use four exact-state units, two independently saved range
proofs, final strategy assembly, the public draw theorem, and its axiom audit.
All component tests and the native controller build passed in the same run.
Real process-group SIGINT interruption and resume have
passed: the first proof receipt survives and is reused, and the second batch
finishes on resume. The fixture's first range compilation initially failed while
importing Mathlib under an 8 GiB virtual address-space limit; the test passed with
a 32 GiB limit. This is a virtual address-space cap, not measured RAM use.
`UnitSource.lean` keeps text
generation separate from the Go-state child, so the native controller does not
import the complete Go theory. The distributed worker scheduler is not integrated.
No cross-machine resume claim is made
until interruption, merge, corruption and fresh-clone tests have passed.

## Independent workers and portable proof storage (initial implementation history)

`--workers` bounds independent proof children; `--jobs` remains the thread budget
per child. The scheduler uses bounded waves and commits each completed proof
immediately. A failure stops the next wave after the current children have been
collected, so their successful proof artifacts survive. Worker heartbeats do not
overwrite the coordinator's progress file. Wave scheduling can leave a worker
idle behind a slow child; speedup must be measured before changing the scheduler.

`--proof-store PATH` saves content-addressed proof bundles independently of the
local stage cache. A portable key binds the audit pin, complete checker sources,
generated proof source and its dependency inventory using logical project/repo/
work paths. Host names, workspace prefixes, workers and thread counts are absent.
The store retains the main `.olean` and any `.olean.private` or `.olean.server`
companions. The receipt is written last. Restoration checks every retained file,
then the final assembly still imports actual Lean declarations and audits axioms.
Missing or damaged bundles fall back to compilation. The native controller,
two-worker compilation, relocation, importing-assembly, corruption reconstruction
and false-source rejection tests passed on 26287.od in `verify-incremental-v25`.
Real process-group SIGINT and subsequent resume passed in the same run. These
are two workspaces on one host, not a completed different-host acceptance test.
Manual cross-machine assignments and the complete
distributed dataset/fetch integration remain unfinished.

The OD persistent filesystem rejected a package-cache symlink with `ENOSYS`.
Keep the Lean build workspace on the OD ordinary filesystem and place the proof
store on persistent storage. This avoids copying an entire Mathlib cache into
persistent storage. It does not yet provide a checkpoint of an unfinished Rust
search or exact-state expansion. The public 1×1–3×3 tests passed with
this arrangement in verify-incremental-v28; 4×4 remains incomplete.

`--proof-storage temporary` removes generated local proof modules only after the
complete theorem and axiom checks have succeeded. A running or interrupted audit
always keeps its checkpoints. `retain` is the default. The final storage report
records file count and measured bytes; an explicitly selected shared proof store
is separate and keeps its bundles. Later imports or resumes must rebuild missing
local proof artifacts. Retention mode and bounded cleanup tests passed in
`verify-incremental-v25`; complete temporary-mode audit/rebuild remains to be tested.

## Current operational fixes

The default time limit is disabled; a positive `--hours` limit is explicit.
Resource changes no longer invalidate an otherwise matching completed stage.
Generated progress messages flush stdout, including through pipes. These edits
have compiled and the controller tests have passed. They do not make the old whole-stage checkpoint system
into the new small-batch system.

## Frozen producer datasets

`DataStore.lean` saves complete untrusted producer inputs in 8 MiB binary chunks
with content hashes and a final manifest. `--dataset-dir PATH` selects the store;
otherwise an explicit proof store supplies its `datasets` subdirectory. The
manifest binds the pinned producer, checker sources, board, score threshold and
side. A retrieved input still undergoes every Lean leaf/node check.

The native controller and dataset round-trip, cross-workspace reuse, semantic
context mismatch, damaged shared/cache chunk rejection, and empty-input tests
passed on OD in verify-incremental-v29. Full public-entry dataset reuse and
temporary-proof mode are still awaiting integration acceptance. This stores
producer input bytes; packing and assigning actual individual Go units remains
incomplete. Unfinished producer/expansion stages can still restart.

## Integration prepared after v33 (not yet validated)

`Manifest.saveRecords` streams actual witness/node inventories into packs bounded
by 500 records and 8 MiB, saving each pack before the final manifest.
`BatchPipeline` prepares leaf packs from the fixed producer input; `UnitEmit`
prepares exact-state node packs. Content includes the stable ordinal, complete structured state, action and child
references. Cut witnesses are retrieved from the pinned raw dictionary; stored
payloads cannot introduce Lean source. The production context binds the complete
pinned checker and producer input. The structured codec, pack emitter and checkpoint modules compiled on
36185.od in verify-structured-v40. The seven component build/execution steps passed in verify-structured-v42
on 36185.od. Public-entry integration tests remain pending; it is not yet a completed distributed
worker/fetch path.

`RenderState.memoKey` is a compact 64-bit cache hint. The expansion still compares
complete states and independently checks generated entries. Deliberately omitted
negotiation fields or a hash collision cannot certify a different state; they
can cause recomputation. Performance has not yet been measured. The running v33
4×4 job uses the earlier full textual cache key.


`ExpansionCheckpoint.lean` now prepares an unfinished-expansion checkpoint. Each
500 committed candidate units appends bounded packs and atomically advances its
prefix manifest; only new units are written. At successful completion the final
partial pack is committed. Restoration verifies the packed data, semantic
context, ordinals and every independent entry check before populating the cache.
These are candidate-data checkpoints, not proof artifacts. The final range
proofs and theorem assembly are still required. An invalid checkpoint is
reported and rebuilt. `--dataset-dir`, or the dataset area of `--proof-store`,
provides external checkpoint placement. The checkpoint module compiled on 36185.od in verify-structured-v40. Its
corruption, wrong-context and hash-valid-invalid-data tests passed in
verify-structured-v42. Actual process interruption and complete public-entry
acceptance remain pending.
Expansion still holds the complete candidate prefix in memory; this change does
not provide a bounded-memory search, a Rust-search checkpoint, or an accepted
cross-host scheduling implementation.

After the complete 1×1–4×4 acceptance target is achieved, the next user-authorized
stage is a cautious 5×5 audit on the longest-lived available OD. Compute and
large artifacts must remain on OD. Capacity must be checked before choosing
ordinary OD disk or persistent storage; parent-filesystem capacity alone does
not establish a persistent-store quota. This follow-up has not started.


## Accepted interruption integration (v46)

On 36185.od, checkpoint-interrupt-v46 completed successfully in 57.780 seconds
on a warm Lean/Mathlib cache. The test sent SIGINT to the actual process group
after a two-unit expansion prefix had been durably committed. A restarted Lean
process revalidated the two-unit prefix, completed both players' range proofs,
and compiled `GoFormal.OneByOne.draw` with the expected native-decide axioms and
without `sorryAx`. Re-expanding the completed prefix produced identical unit
source. This is a complete Go fixture, not a fresh Rust-generation public audit.
The test process had explicit test-only deadlines; public audits still have no
implicit time limit. Candidate checkpoints are not proof artifacts.

The verified SDK fallback runs the pinned official Lean distribution when elan
is absent; it checks the Lean release/commit and Lake release before selecting
the existing installation. It does not change checker semantics or proof
acceptance. The fixture exercised that fallback during proof compilation.

`--input-catalog PATH` selects frozen, untrusted Rust inputs via a small catalog
containing `version`, the complete `pin`, `size`, `points`, and `black`/`white`
artifact descriptors (`name`, `sha256`, `bytes`). Retrieval uses local files or
the existing custom fetch interface. Wrong board, producer pin, digest, or a
missing required side fails; no existing complete input is replaced on failure.
These rejection/transport tests passed in v46. The full public audit still
checks every leaf/node obligation and the final theorem. Cached input retrieval
now precedes Rust toolchain preparation, so a complete frozen dataset does not
require rebuilding its producer. Public-entry integration remains pending.


## Accepted public catalog entry (v51)

The public `lake run audit FILE THEOREM --input-catalog PATH` entry completed
1×1, 2×2 and 3×3 on 36185.od with two workers and two threads per child.
Warm-cache elapsed times were 41.082, 74.652 and 391.291 seconds. All three
compiled the unconditional final theorem and audited its axioms. Inputs were
hash-verified Rust outputs recovered from the earlier small-board v10 archive;
this does not time fresh Rust search. The first two workspaces reused dependency
preparation from prior interrupted attempts; the third workspace was fresh.
The 3×3 certificate had 31 static witnesses, 226 raw nodes, and 875 exact-state
obligations. It differs from the certificate used for earlier v28 timings.
Evidence: `evidence/incremental-public-entry-v51.json`.

A real compiler/temp-file race exposed a workspace-accounting bug: a file may
be atomically renamed after directory enumeration, or recreated under the same
name before a later existence check. The sampler now matches only the original
`noFileOrDirectory` error and rethrows other I/O errors. The concurrent
2,000-write/rename regression test and the public audits passed. Dependency
preparation now explicitly builds ExpansionCheckpoint before launching the
exact-state expansion child. The later v52 fresh-clone run and v60 cross-host assembly passed at the scopes
described below. Complete 4×4 acceptance remains pending.

## Public partial assignments (same-host and two-host 1×1 accepted)

The public entry now accepts `--proof-phase leaves|nodes`, optional
`--proof-side black|white`, `--partition-index I --partition-count N`, and
repeatable `--unit-ordinal I`. An ordinal is zero-based within the selected
side/phase; it selects its enclosing proof batch, so additional obligations in
that bounded batch are checked. Batch index modulo partition count assigns each
batch to one partition. All workers must use the same frozen input, code, and
`--batch-units` value. The per-side/phase work manifest binds the generated proof
sources and complete dependency keys, storing compact key digests rather than
repeating full inventories. This is separate from packed transport unit IDs.

A leaf worker stops before exact-state expansion. A node worker first obtains
the leaf proof dependencies, then checks only assigned node ranges. Every
partial worker requires `--proof-store`; it reports `status: partial` and never
accepts a final game theorem. Shared/fetched, content-addressed proof bundles
allow a subsequent unassigned run to restore compiled ranges, build anything
missing, and import/check the complete final theorem and its axioms. Local
success reports do not replace those imports. The v60 test below accepted two-host assembly for 1×1. This establishes proof
bundle portability at that scope; it does not establish large-board scaling
or complete 4×4 acceptance.

The v56 acceptance run compiled the public controller, checked partition coverage
and disjointness, duplicate ordinal selection, invalid ordinal rejection, and
empty partitions. Two separate 1×1 workspaces compiled disjoint Black/White node
ranges. An unassigned third workspace restored eight proof bundles and accepted
the unconditional 1×1 theorem and its axioms. Both partitions had identical
source-bound manifest identities. See `evidence/incremental-proof-assignments-v56.json`.

## Fresh published clone (v52)

A clean clone of published core commit `fa32168432839b1f28e3053f1fe98cf10ea34578`
was verified before linking an existing OD Lean/Mathlib installation. Separate
fresh workspaces accepted the unconditional 1×1, 2×2 and 3×3 final theorems and
their axiom reports through the public entry. Elapsed public-command times were
112.624, 129.638 and 391.419 seconds. These measurements include workspace
preparation with a warm SDK/cache and use hash-verified frozen Rust inputs;
they exclude Rust search and installation. They are not a fresh acceptance of
subsequent source changes. See `evidence/incremental-fresh-clone-v52.json`.

## Actual public interruption and selected leaf (v59)

A real public 1×1 audit was interrupted with process-group SIGINT after its
first proof batch committed. It returned in 0.064 seconds after the signal.
The identical command and workspace resumed in 47.555 seconds, accepted the
unconditional theorem and axiom report, and retained the first proof receipt
byte for byte. This is an actual public-entry test, beyond the earlier v46
expansion fixture.

A separate public 3×3 leaf worker selected ordinal 13 with `--batch-units 1`.
It compiled exactly `AuditBlackLeafBatch_13_1` in 74.083 seconds, including
workspace preparation. Its report remained partial and did not accept the
3×3 final theorem. This time is not a per-leaf steady-state benchmark.
See `evidence/incremental-public-interrupt-v59.json`.

## Two-host assembly and duplicate import (v60)

36185.od and 17221.od compiled disjoint Black/White 1×1 node partitions with
identical per-side manifest identities. A 120 KiB, SHA256-verified archive
transferred the second host's proof bundles. The coordinator verified exact
coverage and disjointness, imported the archive twice, and checked duplicate
files for byte equality. A new unassigned public audit then restored all eight
proof bundles and accepted the unconditional 1×1 final theorem and its axiom
report in 92.604 seconds. The axiom inventory includes the accepted
`native_decide` dependencies; no ordinary success receipt replaces an import.
This test does not establish corruption recovery for this cross-host case or
linear parallel speedup. See `evidence/incremental-crosshost-assembly-v60.json`.

## Partial-progress reporting (v61)

The public controller and targeted Lean regression tests compiled on 36185.od.
Partial workers use assigned obligation counts instead of global witness ordinals
as completion counts, and their JSON and terminal display never claim a root or
final theorem accepted. Tests covered a selected leaf (1/1), selected exact-state
nodes (2/2), and unchanged global ordinal handling for full audits. This targeted
check is not a fresh full-board acceptance of the changed controller.
See `evidence/incremental-partial-progress-v61.json`.

## Recovery of a copied cross-host proof store (v62)

On 17221.od, a copy of the previously accepted cross-host partition store was
used to test a deliberately corrupt primary olean and then a missing primary
olean. Each case ran the real public selected-node audit, reported
`AUDIT_PROOF_STORE_REBUILD`, recompiled and committed `AuditBlackRange_1_1`,
and verified the regenerated artifact digest. The partial report did not
accept the final theorem. Elapsed command times, including fresh workspace
preparation, were 77.084 and 77.582 seconds. Original accepted stores were not
modified. See `evidence/incremental-proof-recovery-v62.json`.

## Measured proof-storage estimate (partial public-entry acceptance v65)

Before copying a compiled batch to the selected proof store, the controller
measures its primary olean and private/server companions. It reports this
bundle's byte count and an equal-size extrapolation across the assigned batches
in the current phase. This is a sample-based estimate, not an audit-wide total
or an upper bound. Inputs, reusable dependencies, and existing store contents
are excluded. Local retained batches receive the same warning.

Available filesystem bytes are read with portable `df -Pk`; failure is reported
as unknown. Filesystem capacity is not a quota or a guarantee that persistent
storage can hold a full audit. No large persistent upload is enabled by this
estimate. The estimate runs once per proof batch, rather than once per node.

## Published partition/progress controller, fresh clone (v63)

A clean clone of published commit `67b114abd69a6c9ba226ab39812b19bad94c71f4`
accepted the complete 1×1, 2×2 and 3×3 final theorems and axiom reports through
the public entry on 36185.od. Command times were 111.626, 127.640 and 386.428
seconds. The SDK/Mathlib installation was warm and inputs were frozen,
hash-verified Rust outputs; Rust generation was not run. This verifies the
published assignment and partial-progress changes, not subsequent storage
estimate changes. See `evidence/incremental-fresh-clone-v63.json`.

The v65 acceptance compiled the controller and Lean storage/progress regression
tests, then ran a real public selected-node audit. It checked that a measured
bundle estimate preceded storage commit, and that the terminal partial state
retained its inventory with explicit false root/final acceptance fields. A
previous test revealed that terminal status had overwritten this inventory; the
controller now preserves it. This is not a new complete-board acceptance.

Complete accepted runs also report the exact bytes of generated proof/data
modules before retaining them; this excludes reusable packages and external
stores. Acceptance of this final retention report is part of the next complete
fresh-clone test, not the selected-node v65 test.

## Independently computed overlap (v66)

Four Black/White 1×1 node ranges had been compiled independently on both
36185.od and 17221.od. The storage test verified equal source-bound identities
and equal referenced compiled payloads, retained one existing receipt per
identity, and kept exactly eight distinct receipts for the complete work. This
is a storage-level overlap test; the separate v60 run establishes the complete
1×1 cross-host theorem assembly. No new final theorem was checked by v66.
See `evidence/incremental-proof-overlap-v66.json`.

## Accepted full temporary-mode reconstruction (v71)

The same public 1×1 command and workspace passed twice with
`--proof-storage temporary`. Each run accepted the unconditional theorem and
its expected axiom list, recorded the generated proof bytes, and removed all
generated `.olean` bundles. The second run compiled and committed both player
proof batches again, then accepted the final theorem again. Reusable dependency
caches stayed available. This verifies complete temporary-mode reconstruction
for 1×1; it does not establish 4×4 performance or acceptance.
[Verified evidence](../evidence/incremental-temporary-full-v71.json).
