import Tools.Audit.Pipeline

/-! Small controller tests. No game search or generated proof is executed. -/
open Lean System GoFormal.Audit

private def rejects (action : IO Unit) : IO Unit := do
  let rejected ← try action; pure false catch _ => pure true
  ensure rejected "Expected rejection"

def main (args : List String) : IO Unit := do
  if let ["--hold-stage", directory] := args then
    let repo ← IO.currentDir
    let work := FilePath.mk directory
    IO.FS.createDirAll work
    let options : GoFormal.Audit.Options := {repo, work, memoryGiB := 2, diskGiB := 1, hours := 1}
    let ctx ← context options (← manifest options)
    let input := work / "input.txt"
    let output := work / "output.txt"
    IO.FS.writeFile input "checkpoint survives interrupt\n"
    let _ ← stage ctx "prior" "/usr/bin/cp" #[input.toString, output.toString] work #[output] #[input]
    let _ ← stage ctx "interrupted" "/bin/sleep" #["60"] work
    return

  let repo ← IO.currentDir
  let work := repo.parent.get! / s!"audit-controller-test-{← IO.monoNanosNow}"
  let args := ["GoFormal/FiveByFiveDraw.lean", "GoFormal.FiveByFive.draw",
    "--repo-dir", repo.toString, "--work-dir", work.toString]
  let options ← parse (args ++ ["--plan", "--jobs", "32", "--memory-gib", "2",
    "--disk-gib", "1", "--hours", "1"])
  ensure (options.jobs == 32 && options.mode == "plan") "CLI resource parsing"
  ensure (!(← work.pathExists)) "Plan created a workspace"
  rejects (do let _ ← parse (args ++ ["--jobs", "0"]); pure ())
  rejects (do let _ ← parse (args ++ ["--plan", "--status"]); pure ())
  rejects (do let _ ← parse ["wrong", "theorem"]; pure ())
  rejects (do let _ ← parse (args ++ ["--work-dir", (repo / "unsafe").toString]); pure ())
  let pin ← manifest options
  let fresh ← status options pin
  ensure (fresh.getObjValD "completed_report_evidence_valid" == toJson false) "Fresh status claimed acceptance"
  ensure (!(← work.pathExists)) "Status created a workspace"
  let axioms ← finalAxioms "'GoFormal.FiveByFive.draw' depends on axioms:\n[propext,\n Classical.choice, Quot.sound, Lean.ofReduceBool]\n"
  ensure (axioms.size == 4) "Multiline axiom parsing"
  let nativeReport := "'GoFormal.OneByOne.draw' depends on axioms: [propext, audit_root_checked._native.native_decide.ax_1, audit_white_root_checked._native.native_decide.ax_1]\n"
  let nativeAxioms ← finalAxioms nativeReport "GoFormal.OneByOne.draw" true 0
  ensure (nativeAxioms.size == 3) "Pinned Lean native axiom parsing"
  ensure (nativeAxiomAllowed "ImportedRoots.audit_root_checked._native.native_decide.ax_1" 0)
    "Relative native axiom name rejected"
  rejects (do let _ ← finalAxioms nativeReport "GoFormal.OneByOne.draw" false 0; pure ())
  ensure (nativeAxiomAllowed "pure_valid_0._native.native_decide.ax_1" 1) "Known leaf native axiom rejected"
  ensure (nativeAxiomAllowed "GoFormal.ImportedRoots.pure_valid_0._native.native_decide.ax_1✝" 1)
    "Private native axiom display rejected"
  for bad in #["pure_valid_1._native.native_decide.ax_1",
      "unprovedRoot._native.native_decide.ax_1", "fake.audit_root_checked._native.native_decide.ax_1",
      "audit_root_checked._native.native_decide.ax_zero", "audit_root_checked._native.native_decide.ax_0"] do
    ensure (!(nativeAxiomAllowed bad 1)) "Unknown or out-of-range native axiom accepted"
  for bad in #["", "'GoFormal.FiveByFive.draw' depends on axioms: missing",
    "'GoFormal.FiveByFive.draw' depends on axioms: [sorryAx]",
    "'GoFormal.FiveByFive.draw' depends on axioms: [unprovedRoot]",
    "'GoFormal.FiveByFive.draw' depends on axioms: [propext",
    "'GoFormal.FiveByFive.draw' does not depend on any axioms\nerror: failure"] do
    rejects (do let _ ← finalAxioms bad; pure ())
  IO.FS.createDirAll work
  let ctx ← context {options with mode := "full"} pin
  let input := work / "input.txt"
  let output := work / "output.txt"
  IO.FS.writeFile input "original\n"
  let run := stage ctx "copy-metadata" "/usr/bin/cp" #[input.toString, output.toString] work #[output] #[input]
  let _ ← run
  let receipt := work / "logs/copy-metadata.receipt.json"
  let first ← IO.FS.readFile receipt
  let _ ← run
  ensure ((← IO.FS.readFile receipt) == first) "Matching checkpoint was not reused"
  IO.FS.writeFile output "corrupt\n"
  let corrupt ← status options pin
  let stages ← asIO (corrupt.getObjValAs? (Array Json) "stages")
  ensure (stages.size == 1 && stages[0]!.getObjValD "saved_evidence_valid" == toJson false)
    "Stale output accepted"
  let _ ← run
  ensure ((← IO.FS.readFile output) == "original\n") "Corrupt output was not recomputed"
  IO.FS.writeFile input "changed\n"
  let _ ← run
  ensure ((← IO.FS.readFile output) == "changed\n") "Changed input reused old proof"
  IO.FS.withFile (work / "audit.lock") .append fun lock => do
    ensure (← lock.tryLock) "Cannot acquire test lock"
    let locked ← status options pin
    ensure (locked.getObjValD "active" == toJson true) "Concurrent workspace lock not detected"
    lock.flush -- Preserve handle lifetime until after the status query.
  observe ctx.progress options "AUDIT_GENERATED_COUNTS {\"nodes\":7,\"leaves\":3}"
  observe ctx.progress options "AUDIT_LEAVES_BEGIN 3"
  observe ctx.progress options "AUDIT_LEAF_POSITION 2/3"
  observe ctx.progress options "AUDIT_LEAVES_END 3"
  observe ctx.progress options "AUDIT_ROOT_CHECK_BEGIN"
  let state ← jsonFile (work / "audit-state.json")
  ensure (state.getObjValD "full_proof_accepted" == toJson false &&
    state.getObjValD "root_proof_accepted" == toJson false) "Progress fabricated proof acceptance"
  IO.println s!"LEAN_AUDIT_CONTROLLER_TESTS_PASSED; metadata only; retained test workspace={work}"
