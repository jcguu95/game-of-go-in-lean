import Tools.Audit.StoragePlan
open Lean System GoFormal.Audit

def main : IO Unit := do
  ensure (StoragePlan.availableBytes "Filesystem 1024-blocks Used Available Capacity Mounted on\n/dev/test 100 25 75 25% /tmp\n" == some (75 * 1024)) "Incorrect portable df Available column"
  ensure (StoragePlan.availableBytes "df: permission denied\n" == none) "Malformed df output became a capacity"
  let root ← IO.currentDir
  let directory := root.parent.get! / s!"storage-plan-test-{← IO.monoNanosNow}"
  IO.FS.createDirAll directory
  let source := directory / "sample.olean"
  IO.FS.writeFile source "0123456789"
  IO.FS.writeFile (directory / "sample.olean.private") "01234"
  let plan ← StoragePlan.estimate source 4 directory
  ensure (plan.getObjValD "sample_bundle_bytes" == toJson (15 : Nat) &&
    plan.getObjValD "sample_bundle_files" == toJson (2 : Nat) &&
    plan.getObjValD "uniform_batch_estimate_bytes" == toJson (60 : Nat) &&
    plan.getObjValD "is_upper_bound" == toJson false) "Estimate lost companion files or claimed an upper bound"
  StoragePlan.warn source 4 directory
  let empty ← try
    let _ ← StoragePlan.estimate (directory / "missing.olean") 4 directory
    pure false
  catch _ => pure true
  ensure empty "Missing bundle produced a fabricated size estimate"
  IO.println "AUDIT_STORAGE_PLAN_TESTS_PASSED"
