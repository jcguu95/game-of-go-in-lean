import Tools.Audit.Progress
import Tools.Audit.Runtime

namespace GoFormal.Audit
open Lean System

structure Context where
  options : Options
  pin : Json
  progress : Progress
  startedMs : Nat
  code : Json
  leanRuntime : IO.Ref (Option Bool)
  /-- Worker heartbeats must not overwrite the coordinator's progress state. -/
  worker : Bool := false

private def codeFiles (repo : FilePath) : Array FilePath :=
  #["Hash", "Config", "Runtime", "Emit", "Progress", "Runner", "Pipeline", "Main",
    "Batches", "ProofStore", "ProofRetention", "StoragePlan", "Fetch", "DataStore", "InputCatalog", "Units", "Manifest", "BatchPipeline", "ExpandUnits", "RenderState", "StateData", "NodeData", "ExpansionCheckpoint", "UnitSource", "UnitEmit"].map
    (fun name => repo / "Tools/Audit" / (name ++ ".lean"))

def fingerprint (paths : Array FilePath) : IO Json := do
  let mut pairs := []
  for path in paths do pairs := pairs ++ [(path.toString, ← identity path)]
  return Json.mkObj pairs

/-- Large Lean modules can emit companion files. A checkpoint must bind those
files too, otherwise a missing private declaration could survive cache checks. -/
private def outputFingerprint (paths : Array FilePath) : IO Json := do
  let mut all := paths
  for path in paths do
    if path.toString.endsWith ".olean" then
      for suffix in #[".private", ".server"] do
        let companion := FilePath.mk (path.toString ++ suffix)
        if (← companion.pathExists) && !all.contains companion then all := all.push companion
  fingerprint all

def context (options : Options) (pin : Json) : IO Context := do
  let now ← IO.monoMsNow
  let progress ← IO.mkRef {phaseStartMs := now : ProgressState}
  let leanRuntime ← IO.mkRef none
  return {options, pin, progress, leanRuntime, startedMs := now, code := ← fingerprint (codeFiles options.repo)}

private def report (ctx : Context) (message : String) : IO Unit := do
  if ctx.worker then
    IO.println s!"AUDIT_WORKER {message}"
    (← IO.getStdout).flush
  else showProgress ctx.progress ctx.options message

partial def workspaceBytes (path : FilePath) : IO Nat := do
  try
    let info ← path.symlinkMetadata
    if info.type == .symlink then return 0
    if info.type == .dir then
      let mut total := 0
      for entry in ← path.readDir do
        total := total + (← workspaceBytes entry.path)
      return total
    return info.byteSize.toNat
  catch error =>
    -- Compilers atomically rename temporary outputs while this sampler runs.
    -- Match the original error: a same-named temp file may already be recreated
    -- by the time an existence check runs. Other I/O errors still fail.
    match error with
    | .noFileOrDirectory .. => return 0
    | _ => throw error

private def evidenceMatches (saved : Json) : IO Bool := do
  try
    let object ← asIO saved.getObj?
    for (path, expected) in object.toList do
      if (← identity (FilePath.mk path)) != expected then return false
    return true
  catch _ => return false

private partial def drain (handle log : IO.FS.Handle) (ctx : Context) (recent : IO.Ref String) : IO Unit := do
  let line ← handle.getLine
  if line.isEmpty then return
  log.putStr line
  log.flush
  recent.set line.trimAscii.copy
  if line.startsWith "AUDIT_" then
    if !(line.startsWith "AUDIT_LEAF_POSITION ") then
      IO.print line
      (← IO.getStdout).flush
    try observe ctx.progress ctx.options line catch _ =>
      IO.println "⚠️ Unrecognized progress record retained in log"
  drain handle log ctx recent

private partial def waitStage {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (ctx : Context) (stage : String) (recent : IO.Ref String) (last : Nat) : IO UInt32 := do
  if let some code ← child.tryWait then return code
  let now ← IO.monoMsNow
  if !ctx.options.withinTimeLimit (now - ctx.startedMs) then
    child.kill
    throw (IO.userError "Total audit time limit exceeded")
  if now - last ≥ 30000 then
    let used ← workspaceBytes ctx.options.work
    report ctx s!"💓 {stage}; disk={used} bytes; last={(← recent.get)}"
    if used > ctx.options.diskGiB * 1024 ^ 3 then
      child.kill
      throw (IO.userError "Workspace disk limit exceeded")
    IO.sleep 1000
    waitStage child ctx stage recent now
  else
    IO.sleep 1000
    waitStage child ctx stage recent last

private def markCompleted (ctx : Context) (stage : String) : IO Unit := do
  if stage == "lean-white-root" then
    let now ← IO.monoMsNow
    ctx.progress.modify fun s => {s with rootAccepted := true, leavesProcessed := true, position := s.leaves.getD 0, phase := "final", phaseStartMs := now}

/-- Each saved output is bound to the exact inputs, source and pin.
A failed or interrupted stage never yields an accepted receipt. -/
def stage (ctx : Context) (name command : String) (args : Array String) (cwd : FilePath)
    (outputs : Array FilePath := #[]) (inputs : Array FilePath := #[])
    (restore : Option (IO Bool) := none) (restoreKind := "compiled proof artifacts") : IO String := do
  let (command, args) ← Runtime.command ctx.leanRuntime command args
  let logs := ctx.options.work / "logs"
  IO.FS.createDirAll logs
  report ctx s!"▶️ {name}; fingerprinting inputs"
  let before ← fingerprint inputs
  let key := Json.mkObj [("command", toJson command), ("args", toJson args),
      ("cwd", toJson cwd.toString), ("inputs", before), ("pin", ctx.pin), ("code", ctx.code)]
  let receipt := logs / (name ++ ".receipt.json")
  let stdout := logs / (name ++ ".stdout.log")
  let stderr := logs / (name ++ ".stderr.log")
  if !outputs.isEmpty && (← receipt.pathExists) then
    let old ← jsonFile receipt
    if old.getObjValD "key" == key && old.getObjValD "accepted" == toJson true &&
       (← evidenceMatches (old.getObjValD "outputs")) then
      markCompleted ctx name
      report ctx s!"♻️ {name}: saved outputs verified"
      return (← IO.FS.readFile stdout) ++ (← IO.FS.readFile stderr)
  if !outputs.isEmpty then
    if let some restore := restore then
      if ← restore then
        ensure ((← fingerprint inputs) == before &&
          (← workspaceBytes ctx.options.work) ≤ ctx.options.diskGiB * 1024 ^ 3 &&
          ctx.options.withinTimeLimit ((← IO.monoMsNow) - ctx.startedMs))
          "Restored output dependencies or execution limits changed"
        let after ← outputFingerprint outputs
        IO.FS.writeFile stdout s!"Restored {restoreKind} for {name}\n"
        IO.FS.writeFile stderr ""
        atomicJson receipt (Json.mkObj [("key", key), ("outputs", after),
          ("accepted", toJson true), ("restored_compiled_artifacts", toJson (restoreKind == "compiled proof artifacts")),
          ("restored_output_kind", toJson restoreKind)])
        markCompleted ctx name
        report ctx s!"♻️ {name}: {restoreKind} restored"
        return ""
  ensure ((← workspaceBytes ctx.options.work) ≤ ctx.options.diskGiB * 1024 ^ 3) "Disk limit exceeded"
  let recent ← IO.mkRef ""
  let (limitedCommand, limitedArgs) := if System.Platform.isOSX then
    (command, args)
    else ("prlimit", #[s!"--as={ctx.options.memoryGiB * 1024 ^ 3}", "--", command] ++ args)
  if System.Platform.isOSX then
    IO.println "⚠️ macOS: address-space limits are unavailable; memory is not hard-capped. Use small-board audits with an appropriate thread budget."
  let process ← IO.Process.spawn {cmd := limitedCommand, args := limitedArgs, cwd := some cwd, stdout := .piped, stderr := .piped}
  let output ← IO.FS.Handle.mk stdout .write
  let errors ← IO.FS.Handle.mk stderr .write
  let outTask ← IO.asTask (drain process.stdout output ctx recent)
  let errTask ← IO.asTask (drain process.stderr errors ctx recent)
  try
    let code ← waitStage process ctx name recent (← IO.monoMsNow)
    IO.ofExcept outTask.get
    IO.ofExcept errTask.get
    if code != 0 then
      atomicJson receipt (Json.mkObj [("key", key), ("exit_code", toJson code.toNat),
        ("outputs", Json.mkObj []), ("accepted", toJson false)])
      throw (IO.userError s!"{name} exited with code {code}; logs: {stdout}, {stderr}. No full proof accepted.")
    report ctx s!"{name}: verifying saved input/output hashes"
    let accepted := code == 0 && (← fingerprint inputs) == before &&
      (← workspaceBytes ctx.options.work) ≤ ctx.options.diskGiB * 1024 ^ 3 &&
      ctx.options.withinTimeLimit ((← IO.monoMsNow) - ctx.startedMs)
    let after ← outputFingerprint outputs
    let record := Json.mkObj [("key", key), ("exit_code", toJson code.toNat),
      ("outputs", after), ("accepted", toJson accepted),
      ("execution_limits", Json.mkObj [("memory_gib", toJson ctx.options.memoryGiB),
        ("disk_gib", toJson ctx.options.diskGiB), ("hours", toJson ctx.options.hours)])]
    atomicJson receipt record
    ensure accepted s!"{name} failed; logs: {stdout}, {stderr}. No full proof accepted."
    markCompleted ctx name
    report ctx s!"✅ {name} complete"
    return (← IO.FS.readFile stdout) ++ (← IO.FS.readFile stderr)
  catch error =>
    process.kill
    ctx.progress.modify fun s => {s with failed := true}
    report ctx s!"❌ {name}: {error}"
    throw error

/-- A metadata-only status query. It does not run Lean or manufacture a proof. -/
def status (options : Options) (pin : Json) : IO Json := do
  let lockFile := options.work / "audit.lock"
  let active ← if ← lockFile.pathExists then IO.FS.withFile lockFile .read fun lock => do
    return !(← lock.tryLock)
    else pure false
  let logs := options.work / "logs"
  let code ← fingerprint (codeFiles options.repo)
  let mut stages := #[]
  if ← logs.pathExists then
    for entry in ← logs.readDir do
      if entry.fileName.endsWith ".receipt.json" then
        let saved ← jsonFile entry.path
        let key := saved.getObjValD "key"
        let valid := saved.getObjValD "accepted" == toJson true && key.getObjValD "pin" == pin &&
          key.getObjValD "code" == code && (← evidenceMatches (key.getObjValD "inputs")) &&
          (← evidenceMatches (saved.getObjValD "outputs"))
        stages := stages.push (Json.mkObj [("stage", toJson entry.fileName),
          ("saved_evidence_valid", toJson valid),
          ("saved_limits", saved.getObjValD "execution_limits")])
  let last ← if ← (options.work / "audit-state.json").pathExists then
    jsonFile (options.work / "audit-state.json") else pure Json.null
  let reportFile := options.work / "audit-report.json"
  let mut completed := false
  if ← reportFile.pathExists then
    try
      let report ← jsonFile reportFile
      let accepted := stages.filter fun item => item.getObjValD "saved_evidence_valid" == toJson true
      completed := report.getObjValD "status" == toJson "passed" &&
        report.getObjValD "pin" == pin && report.getObjValD "unconditional" == toJson true &&
        report.getObjValD "theorem" == toJson options.theoremName &&
        report.getObjValD "final_source" == (← identity (options.repo / "GoFormal" / (options.moduleName ++ ".lean"))) &&
        report.getObjValD "final_artifact" == (← identity
          (options.work / "lean-project/.lake/build/lib/lean/GoFormal" / (options.moduleName ++ ".olean"))) &&
        (accepted.any (fun item => item.getObjValD "stage" == toJson "lean-root-and-all-leaves.receipt.json") ||
          accepted.any (fun item => item.getObjValD "stage" == toJson "compile-AuditRoot.receipt.json")) &&
        accepted.any (fun item => item.getObjValD "stage" == toJson "lean-unconditional-result.receipt.json") &&
        (accepted.any (fun item => item.getObjValD "stage" == toJson "lean-white-root.receipt.json") ||
          accepted.any (fun item => item.getObjValD "stage" == toJson "compile-AuditWhiteRoot.receipt.json"))
    catch _ => completed := false
  return Json.mkObj [("active", toJson active), ("safe_to_start_resume", toJson (!active)),
    ("last_state", last), ("stages", Json.arr stages),
    ("completed_report_evidence_valid", toJson completed),
    ("note", toJson "Recheck exact keys/output hashes on resume; the interrupted stage restarts")]

end GoFormal.Audit
