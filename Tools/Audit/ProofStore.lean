import Tools.Audit.Runner
import Tools.Audit.Fetch
import Tools.Audit.StoragePlan

/-! Portable proof artifacts for a fixed source, dependency inventory and checker.
Hosts, work-directory prefixes and resource settings do not identify a theorem.
Receipts locate compiled artifacts; final assembly still imports the proofs and
checks its axioms. This store does not turn a producer success log into a proof. -/
namespace GoFormal.Audit.ProofStore
open Lean System

structure StoredFile where
  suffix : String
  artifact : Fetch.Artifact
  deriving ToJson, FromJson, Inhabited

structure Receipt where
  version : Nat := 1
  key : Json
  files : Array StoredFile
  deriving ToJson, FromJson

private def logicalPath (ctx : Context) (project path : FilePath) : IO String := do
  let value := path.normalize.toString
  for (label, root) in #[("project", project), ("repo", ctx.options.repo), ("work", ctx.options.work)] do
    let pathPrefix := root.normalize.toString ++ "/"
    if value.startsWith pathPrefix then
      return label ++ "/" ++ (value.drop pathPrefix.length).toString
  throw (IO.userError s!"Proof dependency outside identified project/repo/work roots: {path}")

private def portableFingerprint (ctx : Context) (project : FilePath)
    (paths : Array FilePath) : IO Json := do
  let mut pairs := []
  for path in paths do
    let name ← logicalPath ctx project path
    ensure (!(pairs.any (fun pair => pair.1 == name))) "Duplicate portable dependency identity"
    pairs := pairs ++ [(name, ← identity path)]
  return Json.mkObj pairs

/-- Binds the complete checker, pin, source, and dependencies, including data.
The same inventory under another workspace produces the same identity. -/
def key (ctx : Context) (project source : FilePath) (inputs : Array FilePath) : IO Json := do
  let mut code := []
  for (path, value) in (← asIO ctx.code.getObj?).toList do
    code := code ++ [(← logicalPath ctx project path, value)]
  return Json.mkObj [("version", toJson (1 : Nat)), ("pin", ctx.pin),
    ("code", Json.mkObj code), ("dependencies", ← portableFingerprint ctx project inputs),
    ("source", ← identity source), ("module", toJson (← logicalPath ctx project source))]

def id (key : Json) : String := Hash.digest key.compress.toUTF8

private def copyAtomic (source target : FilePath) : IO Unit := do
  IO.FS.createDirAll target.parent.get!
  let temporary := FilePath.mk (target.toString ++ s!".tmp.{← IO.monoNanosNow}")
  try
    IO.FS.withFile source .read fun input =>
      IO.FS.withFile temporary .write fun output => do
        repeat
          let bytes ← input.read 65536
          if bytes.size == 0 then break
          output.write bytes
        output.flush
    IO.FS.rename temporary target
  catch error =>
    if ← temporary.pathExists then IO.FS.removeFile temporary
    throw error

/-- Restore only an exactly matching bundle. Damaged or missing evidence returns
false so the caller recompiles. No successful receipt substitutes for a module. -/
def restore (ctx : Context) (key : Json) (target : FilePath) : IO Bool := do
  let some store := ctx.options.proofStore | return false
  let receipt := store / (id key ++ ".proof.json")
  if !(← receipt.pathExists) then return false
  try
    let saved : Receipt ← asIO (fromJson? (← jsonFile receipt))
    ensure (saved.version == 1 && saved.key == key && !saved.files.isEmpty)
      "Proof store context mismatch"
    ensure (saved.files[0]!.suffix == "") "Proof bundle lacks its main olean"
    let mut suffixes : Array String := #[]
    let mut fetched := #[]
    for item in saved.files do
      ensure ((item.suffix == "" || item.suffix == ".private" || item.suffix == ".server") &&
        !suffixes.contains item.suffix) "Invalid proof artifact sidecar"
      suffixes := suffixes.push item.suffix
      let options : Fetch.Options := {cache := ctx.options.work / "proof-cache", source := if ctx.options.fetchCommand.isSome then none else some store, command := ctx.options.fetchCommand, arguments := ctx.options.fetchArguments, maxBytes := ctx.options.diskGiB * 1024 ^ 3}
      let path ← Fetch.file options item.artifact
      fetched := fetched.push (path, FilePath.mk (target.toString ++ item.suffix))
    for (source, target) in fetched do copyAtomic source target
    for suffix in #[".private", ".server"] do
      let path := FilePath.mk (target.toString ++ suffix)
      if !suffixes.contains suffix && (← path.pathExists) then IO.FS.removeFile path
    IO.println s!"♻️ AUDIT_PROOF_STORE_REUSED {id key}"
    (← IO.getStdout).flush
    return true
  catch _ =>
    IO.println s!"⚠️ AUDIT_PROOF_STORE_REBUILD {id key}: missing, changed or damaged artifacts"
    (← IO.getStdout).flush
    return false

/-- Commit the bundle after a successful Lean compilation. Artifact filenames
include their content digest, so concurrent identical work cannot overwrite an
unrelated payload. The receipt is the final atomic commit. -/
def save (ctx : Context) (key : Json) (source : FilePath) (batchCount : Nat := 1) : IO Unit := do
  let some store := ctx.options.proofStore | return
  IO.FS.createDirAll store
  StoragePlan.warn source batchCount store
  let mut files := #[]
  for suffix in #["", ".private", ".server"] do
    let path := FilePath.mk (source.toString ++ suffix)
    if ← path.pathExists then
      let sha256 ← Hash.file path
      let bytes := (← path.metadata).byteSize.toNat
      let name := sha256 ++ "-proof.olean" ++ suffix
      copyAtomic path (store / name)
      ensure ((← Hash.file (store / name)) == sha256) "Proof artifact changed during storage"
      files := files.push {suffix, artifact := {name, sha256, bytes}}
  ensure (!files.isEmpty && files[0]!.suffix == "") "Missing proof artifact"
  atomicJson (store / (id key ++ ".proof.json")) (toJson ({key, files} : Receipt))

end GoFormal.Audit.ProofStore
