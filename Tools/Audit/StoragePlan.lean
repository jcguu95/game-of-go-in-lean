import Tools.Audit.Config

/-! Storage estimates are operational information, not proof evidence. A sample
bundle does not bound later bundles, and filesystem free space is not a quota. -/
namespace GoFormal.Audit.StoragePlan
open Lean System

/-- Parse the Available column of portable `df -Pk` output. -/
def availableBytes (output : String) : Option Nat := do
  let lines := (output.splitOn "\n").filter (fun line => !line.trimAscii.isEmpty)
  let line ← lines.reverse.head?
  let words := (line.splitOn " ").filter (· != "")
  let value ← words[3]?
  let kib ← value.toNat?
  return kib * 1024

def freeBytes (directory : FilePath) : IO (Option Nat) := do
  try
    let output ← IO.Process.output {cmd := "df", args := #["-Pk", directory.toString]}
    if output.exitCode != 0 then return none
    return availableBytes output.stdout
  catch _ => return none

/-- Measure one compiled bundle before retaining/copying it. The extrapolation
assumes equally sized bundles in this phase; it excludes inputs and SDK/cache. -/
def estimate (source : FilePath) (batchCount : Nat) (destination : FilePath) : IO Json := do
  let mut bytes := 0
  let mut files := 0
  for suffix in #["", ".private", ".server"] do
    let path := FilePath.mk (source.toString ++ suffix)
    if ← path.pathExists then
      bytes := bytes + (← path.metadata).byteSize.toNat
      files := files + 1
  ensure (files > 0 && batchCount > 0) "Storage estimate requires a compiled bundle and a nonempty phase"
  let available ← freeBytes destination
  return Json.mkObj [
    ("sample_bundle_bytes", toJson bytes), ("sample_bundle_files", toJson files),
    ("phase_batch_count", toJson batchCount),
    ("uniform_batch_estimate_bytes", toJson (bytes * batchCount)),
    ("filesystem_available_bytes", toJson available),
    ("destination", toJson destination.toString),
    ("is_upper_bound", toJson false),
    ("warning", toJson "Measured one compiled bundle. Equal-size extrapolation for this phase only; not a total audit size or upper bound. Excludes producer data, dependencies, and existing store contents. Filesystem free space is not a storage quota. Retained olean files can be very large.")]

def warn (source : FilePath) (batchCount : Nat) (destination : FilePath) : IO Unit := do
  let plan ← estimate source batchCount destination
  IO.println s!"⚠️ AUDIT_PROOF_STORAGE_ESTIMATE {plan.compress}"
  (← IO.getStdout).flush

end GoFormal.Audit.StoragePlan
