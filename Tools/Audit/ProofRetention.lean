import Tools.Audit.Config

/-! Local proof retention is a storage choice after a complete accepted audit.
No checkpoint is removed from a running or interrupted audit. Missing artifacts
must be rebuilt on a later import or resume. Shared stores are separately chosen. -/
namespace GoFormal.Audit.ProofRetention
open Lean System

private def generated (name moduleName : String) : Bool :=
  (name.startsWith "Audit" || name.startsWith (moduleName ++ ".") ||
    name.startsWith "SquareBoardDraw.") &&
  (name.endsWith ".olean" || name.endsWith ".olean.private" || name.endsWith ".olean.server")

/-- Inspect only generated proof files in this audit's GoFormal output directory.
Reusable theory and package caches are excluded from deletion. -/
def files (project : FilePath) (moduleName : String) : IO (Array FilePath) := do
  let directory := project / ".lake/build/lib/lean/GoFormal"
  let mut result := #[]
  if ← directory.pathExists then
    for entry in ← directory.readDir do
      if generated entry.fileName moduleName then result := result.push entry.path
  return result

def apply (options : GoFormal.Audit.Options) (project : FilePath) : IO Json := do
  let paths ← files project options.moduleName
  let mut bytes := 0
  for path in paths do bytes := bytes + (← path.metadata).byteSize.toNat
  if !options.retainOleans then
    for path in paths do IO.FS.removeFile path
    IO.println s!"AUDIT_TEMPORARY_PROOFS_DISCARDED {paths.size} files; {bytes} bytes; future imports/resume rebuild missing modules"
    (← IO.getStdout).flush
  return Json.mkObj [("local_retained", toJson options.retainOleans),
    ("local_proof_files", toJson paths.size), ("local_proof_bytes", toJson bytes),
    ("shared_store_separately_retained", toJson options.proofStore.isSome)]

end GoFormal.Audit.ProofRetention
