import Tools.Audit.Progress
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let work := repo.parent.get! / s!"partial-progress-test-{← IO.monoNanosNow}"
  IO.FS.createDirAll work
  let options : GoFormal.Audit.Options := {repo, work, proofPhase := some "leaves"}
  let progress ← IO.mkRef ({
    phase := "leaves"
    leaves := some 31
    position := 1
    assignedObligations := some 1
    rootAccepted := true } : ProgressState)
  observe progress options "AUDIT_LEAF_POSITION 13/31"
  ensure ((← progress.get).position == 1) "A global leaf ordinal became a completion count"
  showProgress progress options "partial leaf complete"
  let json ← jsonFile (work / "audit-state.json")
  ensure (json.getObjValD "root_proof_accepted" == toJson false &&
    json.getObjValD "full_proof_accepted" == toJson false &&
    json.getObjValD "assigned_obligation_total" == toJson (1 : Nat))
    "Partial progress claimed a root proof or lost its assigned denominator"
  progress.modify fun state => {state with assignedObligations := none}
  observe progress {options with proofPhase := none} "AUDIT_LEAF_POSITION 13/31"
  ensure ((← progress.get).position == 13) "Full-audit ordinal reporting changed"
  progress.modify fun state => { state with
    phase := "unit-nodes"
    exactNodes := some 4
    nodePosition := 2
    assignedObligations := some 2 }
  showProgress progress {options with proofPhase := some "nodes"} "partial nodes complete"
  let json ← jsonFile (work / "audit-state.json")
  ensure (json.getObjValD "root_proof_accepted" == toJson false &&
    json.getObjValD "assigned_obligation_total" == toJson (2 : Nat) &&
    json.getObjValD "exact_node_total" == toJson (4 : Nat)) "Partial node inventory was misleading"
  progress.modify fun state => {state with nodePosition := 1}
  writeProgress progress {options with proofPhase := some "nodes"} "batch committed" (← timestamp)
  let committed ← jsonFile (work / "audit-state.json")
  ensure (committed.getObjValD "exact_nodes_checked" == toJson (1 : Nat)) "Committed counters were stale without a terminal print"
  progress.modify fun state => {state with nodePosition := 2}
  finishProgress progress {options with proofPhase := some "nodes"} false
  let final ← jsonFile (work / "audit-state.json")
  ensure (final.getObjValD "root_proof_accepted" == toJson false &&
    final.getObjValD "full_proof_accepted" == toJson false &&
    final.getObjValD "assigned_obligation_total" == toJson (2 : Nat) &&
    final.getObjValD "exact_node_total" == toJson (4 : Nat) &&
    final.getObjValD "exact_nodes_checked" == toJson (2 : Nat)) "Final partial status lost its measured inventory"
  let rejected ← try
    finishProgress progress options true
    pure false
  catch _ => pure true
  ensure rejected "A partial assignment was marked fully accepted"
  IO.println "AUDIT_PARTIAL_PROGRESS_TESTS_PASSED"
