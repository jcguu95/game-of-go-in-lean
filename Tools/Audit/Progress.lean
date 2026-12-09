import Tools.Audit.Config
import Std.Time

namespace GoFormal.Audit
open Lean System

structure ProgressState where
  phase : String := "setup"
  phaseStartMs : Nat := 0
  lastPrintMs : Nat := 0
  nodes : Option Nat := none
  leaves : Option Nat := none
  terminalNodes : Option Nat := none
  cutNodes : Option Nat := none
  position : Nat := 0
  exactNodes : Option Nat := none
  nodePosition : Nat := 0
  assignedObligations : Option Nat := none
  leafProofsAccepted : Bool := false
  leavesProcessed : Bool := false
  rootAccepted : Bool := false
  failed : Bool := false

abbrev Progress := IO.Ref ProgressState

def timestamp : IO String := do
  let now ← Std.Time.Timestamp.now
  return toString (Std.Time.DateTime.ofTimestampWithZone now Std.Time.TimeZone.UTC)

/-- Commit current measured counts without adding another terminal progress tree. -/
def writeProgress (progress : Progress) (options : Options) (event stamp : String) : IO Unit := do
  let state ← progress.get
  if ← options.work.pathExists then
    atomicJson (options.work / "audit-state.json") (Json.mkObj [
      ("timestamp_utc", toJson stamp), ("event", toJson event), ("phase", toJson state.phase),
      ("nodes", toJson state.nodes), ("leaf_witnesses", toJson state.leaves),
      ("raw_terminal_nodes", toJson state.terminalNodes), ("raw_cut_nodes", toJson state.cutNodes),
      ("leaf_declarations_processed", toJson state.position),
      ("local_leaf_proofs_accepted", toJson state.leafProofsAccepted),
      ("exact_node_total", toJson state.exactNodes), ("exact_nodes_checked", toJson state.nodePosition),
      ("assigned_obligation_total", toJson state.assignedObligations),
      ("partial_proof_phase", toJson options.proofPhase),
      ("root_proof_accepted", toJson (options.proofPhase.isNone && state.rootAccepted)),
      ("full_proof_accepted", toJson false)])


def showProgress (progress : Progress) (options : Options) (event : String := "")
    (force := true) : IO Unit := do
  let now ← IO.monoMsNow
  let state ← progress.get
  if !force && now - state.lastPrintMs < 30000 then return
  progress.modify fun value => {value with lastPrintMs := now}
  let stamp ← timestamp
  let elapsed := now - state.phaseStartMs
  IO.println s!"\n🕒 {stamp}  {if event.isEmpty then state.phase else event}  elapsed={elapsed / 1000}s"
  match state.nodes, state.leaves with
  | some nodes, some leaves => IO.println s!"├─ 🌳 ✅ generated: {nodes} raw nodes; {leaves} distinct static leaf witnesses"
  | _, _ => IO.println "├─ 🌳 ⏳ generating/preparing; totals unknown"
  if let some terminals := state.terminalNodes then
    IO.println s!"├─ 🌿 raw terminal nodes: {terminals}; cut occurrences: {state.cutNodes.getD 0} (may reuse witnesses)"
  if state.phase == "leaves" then
    let total := state.assignedObligations.getD (state.leaves.getD 0)
    let pct := if total == 0 then 1000 else state.position * 1000 / total
    let eta := if state.position == 0 then "unknown (waiting for measured rate)"
      else s!"~{(total - state.position) * elapsed / state.position / 1000}s, extrapolated"
    let label := if state.assignedObligations.isSome then "assigned leaf obligations" else "leaf declarations"
    IO.println s!"├─ 🍃 checking {label}: {state.position}/{total} ({pct / 10}.{pct % 10}%); ETA={eta}"
  else
    IO.println ("├─ 🍃 leaves: " ++ if state.leafProofsAccepted then
      "✅ local witness proofs compiled" else if state.leavesProcessed then
      "✅ declarations processed; whole artifact acceptance pending" else "⏳ pending")
  if state.phase == "unit-nodes" then
    let total := state.assignedObligations.getD (state.exactNodes.getD 0)
    let pct := if total == 0 then 1000 else state.nodePosition * 1000 / total
    let eta := if state.nodePosition == 0 then "unknown (waiting for measured rate)"
      else s!"~{(total - state.nodePosition) * elapsed / state.nodePosition / 1000}s, extrapolated"
    let label := if state.assignedObligations.isSome then "assigned exact-state obligations" else "exact-state obligations"
    IO.println s!"├─ 🔍 {label}: {state.nodePosition}/{total} ({pct / 10}.{pct % 10}%); ETA={eta}"
  else if state.phase == "nodes" then
    IO.println s!"├─ 🔍 checking root: {state.nodes.getD 0} stored nodes; visit total, percentage and ETA unknown"
  else
    IO.println ("├─ 🔍 root: " ++ if options.proofPhase.isSome then "not assembled (partial assignment)"
      else if state.rootAccepted then "✅ compiled proof accepted"
      else if state.phase == "node-data" then "loading node data (not checking nodes)" else "pending")
  IO.println ("└─ 📜 final theorem + axioms: " ++ if state.failed then "❌ failed"
    else if options.proofPhase.isSome then "not checked (partial assignment)" else "acceptance pending")
  (← IO.getStdout).flush
  writeProgress progress options event stamp

/-- Preserve the final measured inventory instead of replacing progress with a
minimal success marker. This is status metadata, never a substitute for proof. -/
def finishProgress (progress : Progress) (options : Options) (accepted : Bool) : IO Unit := do
  ensure (!accepted || options.proofPhase.isNone) "A partial assignment cannot accept a final theorem"
  let path := options.work / "audit-state.json"
  let previous ← if ← path.pathExists then jsonFile path else pure (Json.mkObj [])
  let state ← progress.get
  let updates := [
    ("timestamp_utc", toJson (← timestamp)),
    ("phase", toJson (if accepted then "complete" else "partial-complete")),
    ("partial_proof_phase", toJson options.proofPhase),
    ("leaf_declarations_processed", toJson state.position),
    ("exact_nodes_checked", toJson state.nodePosition),
    ("assigned_obligation_total", toJson state.assignedObligations),
    ("root_proof_accepted", toJson accepted),
    ("full_proof_accepted", toJson accepted),
    ("assigned_proofs_compiled", toJson options.proofPhase.isSome)]
  let old ← asIO previous.getObj?
  atomicJson path (Json.mkObj (old.toList.filter (fun entry =>
    !updates.any (fun update => update.1 == entry.1)) ++ updates))

private def suffix (line marker : String) : String := (line.drop marker.length).toString.trimAscii.copy

def observe (progress : Progress) (options : Options) (line : String) : IO Unit := do
  let line := line.trimAscii.copy
  -- Generated leaf messages use global ordinals. A partial worker reports only
  -- committed assigned batches, rather than treating an ordinal as a count.
  if options.proofPhase == some "leaves" &&
      (line.startsWith "AUDIT_LEAVES_BEGIN " || line.startsWith "AUDIT_LEAF_POSITION " ||
       line.startsWith "AUDIT_LEAVES_END ") then return
  let now ← IO.monoMsNow
  if line.startsWith "AUDIT_GENERATED_COUNTS " then
    let counts ← asIO (Json.parse (suffix line "AUDIT_GENERATED_COUNTS "))
    let nodes ← asIO (counts.getObjValAs? Nat "nodes")
    let leaves ← asIO (counts.getObjValAs? Nat "leaves")
    let terminalNodes := (counts.getObjValAs? Nat "terminal_nodes").toOption
    let cutNodes := (counts.getObjValAs? Nat "cut_nodes").toOption
    progress.modify fun s => {s with nodes := some nodes, leaves := some leaves, terminalNodes, cutNodes, phase := "prepare", phaseStartMs := now}
    showProgress progress options "✅ generated inventory"
  else if line.startsWith "AUDIT_LEAVES_BEGIN " then
    let some total := (suffix line "AUDIT_LEAVES_BEGIN ").toNat? | return
    progress.modify fun s => {s with leaves := some total, position := 0, phase := "leaves", phaseStartMs := now}
    showProgress progress options "▶️ checking leaves"
  else if line.startsWith "AUDIT_LEAF_POSITION " then
    let parts := (suffix line "AUDIT_LEAF_POSITION ").splitOn "/"
    let some a := parts[0]? | return
    let some b := parts[1]? | return
    let some position := a.toNat? | return
    let some total := b.toNat? | return
    progress.modify fun s => {s with position, leaves := some total}
    showProgress progress options "checking leaves" false
  else if line.startsWith "AUDIT_LEAVES_END " then
    let some total := (suffix line "AUDIT_LEAVES_END ").toNat? | return
    progress.modify fun s => {s with position := total, leaves := some total, leavesProcessed := true, phase := "node-data", phaseStartMs := now}
    showProgress progress options "✅ leaf declarations processed"
  else if line.startsWith "AUDIT_ROOT_CHECK_BEGIN" then
    progress.modify fun s => {s with phase := "nodes", phaseStartMs := now}
    showProgress progress options "▶️ checking root nodes"

end GoFormal.Audit
