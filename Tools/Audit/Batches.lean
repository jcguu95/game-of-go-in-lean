import Tools.Audit.ProofStore
import Std.Data.HashSet

/-! Bounded proof artifacts. A batch commits only after a Lean compilation
returns successfully and its source and output identities have been checked.
Its receipt locates that evidence; the final theorem still imports the actual
proof modules and audits its axioms. No success log discharges a theorem. -/
namespace GoFormal.Audit
open Lean System

structure ProofBatch where
  name : String
  source : FilePath
  artifact : FilePath
  inputs : Array FilePath
  obligations : Nat
  deriving Repr, Inhabited

/-- Run one bounded compilation. Reusing a committed artifact does not require
rechecking its obligations; missing or changed evidence recompiles this batch.
The caller must generate closed checker equalities and assemble the final proof. -/
def compileBatch (ctx : Context) (project : FilePath) (batch : ProofBatch) : IO Unit := do
  ensure (!batch.name.isEmpty && batch.name.toList.all (fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
      ('0' ≤ c && c ≤ '9') || c == '_' || c == '-')) "Invalid proof batch name"
  ensure (batch.source != batch.artifact) "Proof source cannot overwrite itself"
  IO.FS.createDirAll batch.artifact.parent.get!
  let toolchain ← asIO (ctx.pin.getObjValAs? String "lean_toolchain")
  let portableKey ← if ctx.options.proofStore.isSome then
    pure (some (← ProofStore.key ctx project batch.source batch.inputs)) else pure none
  let restore := portableKey.map fun key => ProofStore.restore ctx key batch.artifact
  let _ ← stage ctx ("proof-batch-" ++ batch.name) "elan"
    #["run", toolchain, "lake", "env", "lean", s!"-j{ctx.options.jobs}",
      "-o", batch.artifact.toString, batch.source.toString]
    project #[batch.artifact] (batch.inputs.push batch.source) restore
  if let some key := portableKey then
    ensure ((← ProofStore.key ctx project batch.source batch.inputs) == key)
      "Proof inputs changed before portable commit"
    ProofStore.save ctx key batch.artifact
  IO.println s!"AUDIT_BATCH_COMMITTED {batch.name} {batch.obligations}"
  (← IO.getStdout).flush

/-- Each completed batch saves immediately. If this process is stopped, only
the in-progress batch lacks a commit; the next invocation checks prior hashes
and reuses their proof artifacts. The list itself is fixed by the work manifest.
Parallel workers can invoke this function with disjoint assigned lists. -/
def compileBatches (ctx : Context) (project : FilePath) (batches : Array ProofBatch) : IO Unit := do
  let mut seen : Std.HashSet String := {}
  let mut total := 0
  for batch in batches do
    ensure (!seen.contains batch.name) "Repeated proof batch name"
    seen := seen.insert batch.name
    total := total + batch.obligations
  let started ← IO.monoMsNow
  let mut completed := 0
  ensure (ctx.options.workers > 0) "Proof workers must be positive"
  -- Bounded waves avoid an unbounded task queue. Each child commits its proof
  -- immediately, even if another child in this wave takes longer or fails.
  for wave in [0:(batches.size + ctx.options.workers - 1) / ctx.options.workers] do
    let mut tasks := #[]
    let start := wave * ctx.options.workers
    for i in [start:min batches.size (start + ctx.options.workers)] do
      let batch := batches[i]!
      let progress ← IO.mkRef (← ctx.progress.get)
      let child := if ctx.options.workers == 1 then ctx
        else {ctx with progress, worker := true}
      let task ← IO.asTask (compileBatch child project batch)
      tasks := tasks.push (batch, task)
    let mut failure : Option IO.Error := none
    for (batch, task) in tasks do
      match task.get with
      | .error error => if failure.isNone then failure := some error
      | .ok () =>
        completed := completed + batch.obligations
        saveProgress batch completed total started
    if let some error := failure then throw error
where
  saveProgress (batch : ProofBatch) (completed total started : Nat) : IO Unit := do
    ctx.progress.modify fun state =>
      if state.phase == "leaves" then {state with position := completed}
      else if state.phase == "unit-nodes" then {state with nodePosition := completed}
      else state
    let elapsed := (← IO.monoMsNow) - started
    let pct := if total == 0 then 1000 else completed * 1000 / total
    let eta := if completed == 0 then "unknown" else
      s!"{(total - completed) * elapsed / completed / 1000}s (measured extrapolation)"
    let stamp ← timestamp
    atomicJson (ctx.options.work / "batch-progress.json") (Json.mkObj [
      ("timestamp_utc", toJson stamp), ("last_committed_batch", toJson batch.name),
      ("completed", toJson completed), ("total", toJson total),
      ("elapsed_ms", toJson elapsed), ("eta", toJson eta),
      ("full_proof_accepted", toJson false)])
    IO.println s!"🕒 {stamp} ✅ proof obligations {completed}/{total} ({pct / 10}.{pct % 10}%); ETA={eta}"
    (← IO.getStdout).flush

end GoFormal.Audit
