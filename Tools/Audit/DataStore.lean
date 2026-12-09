import Tools.Audit.Runner
import Tools.Audit.Fetch

/-! Frozen untrusted producer inputs, saved as bounded binary chunks. This
preserves identical data across hosts without putting a tree in git. A data
manifest is not proof evidence; every restored input still goes through Lean's
leaf/node checks and final theorem assembly. -/
namespace GoFormal.Audit.DataStore
open Lean System

structure Manifest where
  version : Nat := 1
  key : Json
  sha256 : String
  bytes : Nat
  chunks : Array Fetch.Artifact
  deriving ToJson, FromJson

def directory (options : GoFormal.Audit.Options) : Option FilePath :=
  options.datasetDir.orElse (fun _ => options.proofStore.map (· / "datasets"))

def key (ctx : Context) (inputs : Array FilePath) (side : String) : IO Json := do
  ensure (side == "black" || side == "white") "Invalid dataset side"
  let pathPrefix := ctx.options.repo.normalize.toString ++ "/"
  let mut code := []
  for (path, value) in (← asIO ctx.code.getObj?).toList do
    ensure (path.startsWith pathPrefix) "Dataset checker source outside repository"
    code := code ++ [((path.drop pathPrefix.length).toString, value)]
  let mut sources := []
  for path in inputs do
    ensure (path.normalize.toString.startsWith pathPrefix) "Dataset dependency outside repository"
    sources := sources ++ [((path.normalize.toString.drop pathPrefix.length).toString, ← identity path)]
  return Json.mkObj [("version", toJson (1 : Nat)), ("pin", ctx.pin),
    ("checker", Json.mkObj code), ("sources", Json.mkObj sources),
    ("size", toJson ctx.options.size), ("points", toJson ctx.options.points), ("side", toJson side)]

private def manifestName (key : Json) : String := Hash.digest key.compress.toUTF8 ++ ".data.json"

/-- Commit each bounded chunk while reading; the final manifest is written only
after checking the complete input identity. An unfinished producer run has no
complete input here and may restart. -/
def save (ctx : Context) (key : Json) (input : FilePath) (chunkBytes := 8388608) : IO Unit := do
  let some store := directory ctx.options | return
  ensure (chunkBytes > 0) "Dataset chunk size must be positive"
  IO.FS.createDirAll store
  let before ← identity input
  let (chunks, total) ← IO.FS.withFile input .read fun handle => do
    let mut chunks := #[]
    let mut total := 0
    repeat
      let payload ← handle.read (USize.ofNat chunkBytes)
      if payload.size == 0 then break
      let sha256 := Hash.digest payload
      let name := sha256 ++ "-input.bin"
      let temporary := store / s!"{sha256}.tmp.{← IO.monoNanosNow}"
      IO.FS.writeBinFile temporary payload
      IO.FS.rename temporary (store / name)
      chunks := chunks.push {name, sha256, bytes := payload.size}
      total := total + payload.size
    return (chunks, total)
  ensure ((← identity input) == before) "Producer input changed while saving"
  let sha256 ← asIO (before.getObjValAs? String "sha256")
  let bytes ← asIO (before.getObjValAs? Nat "bytes")
  ensure (total == bytes) "Dataset chunks do not cover the input"
  atomicJson (store / manifestName key) (toJson ({key, sha256, bytes, chunks} : Manifest))
  IO.println s!"AUDIT_DATASET_COMMITTED {manifestName key} {bytes} bytes; {chunks.size} chunks"
  (← IO.getStdout).flush

/-- A damaged/missing dataset falls back to generation. Restored bytes are still
untrusted candidate data; no proof receipt is fabricated by this function. -/
def restore (ctx : Context) (key : Json) (output : FilePath) (chunkBytes := 8388608) : IO Bool := do
  let some store := directory ctx.options | return false
  let descriptor := store / manifestName key
  if !(← descriptor.pathExists) then return false
  let temporary := FilePath.mk (output.toString ++ s!".tmp.{← IO.monoNanosNow}")
  try
    let saved : Manifest ← asIO (fromJson? (← jsonFile descriptor))
    ensure (saved.version == 1 && saved.key == key && saved.bytes ≤ ctx.options.diskGiB * 1024 ^ 3)
      "Dataset context or size mismatch"
    IO.FS.createDirAll output.parent.get!
    let total ← IO.FS.withFile temporary .write fun handle => do
      let mut total := 0
      for chunk in saved.chunks do
        ensure (chunk.bytes > 0 && chunk.bytes ≤ chunkBytes && total + chunk.bytes ≤ saved.bytes)
          "Invalid dataset chunk interval"
        let options : Fetch.Options := {cache := ctx.options.work / "input-cache", source := if ctx.options.fetchCommand.isSome then none else some store, command := ctx.options.fetchCommand, arguments := ctx.options.fetchArguments, maxBytes := chunkBytes}
        let path ← Fetch.file options chunk
        handle.write (← IO.FS.readBinFile path)
        total := total + chunk.bytes
      handle.flush
      return total
    ensure (total == saved.bytes && (← Hash.file temporary) == saved.sha256)
      "Dataset chunks are incomplete or damaged"
    IO.FS.rename temporary output
    IO.println s!"AUDIT_DATASET_REUSED {manifestName key} {saved.bytes} bytes"
    (← IO.getStdout).flush
    return true
  catch _ =>
    if ← temporary.pathExists then IO.FS.removeFile temporary
    IO.println s!"AUDIT_DATASET_REGENERATE {manifestName key}: missing, changed or damaged input"
    (← IO.getStdout).flush
    return false

end GoFormal.Audit.DataStore
