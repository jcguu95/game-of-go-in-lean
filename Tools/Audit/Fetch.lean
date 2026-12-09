import Tools.Audit.Config

/-! Local, shared-storage and user-selected artifact retrieval. Every route
checks the same byte count and digest before committing a cached file. This
validates transport integrity, not a Lean theorem or producer claim. -/
namespace GoFormal.Audit.Fetch
open Lean System

structure Artifact where
  name : String
  sha256 : String
  bytes : Nat
  deriving ToJson, FromJson, Inhabited

structure Options where
  cache : FilePath
  source : Option FilePath := none
  command : Option String := none
  arguments : Array String := #[]
  maxBytes : Nat

private def fileMatches (path : FilePath) (artifact : Artifact) : IO Bool := do
  if !(← path.pathExists) then return false
  return (← path.metadata).byteSize.toNat == artifact.bytes &&
    (← Hash.file path) == artifact.sha256

private def copyBounded (source target : FilePath) (maxBytes : Nat) : IO Unit :=
  IO.FS.withFile source .read fun input =>
    IO.FS.withFile target .write fun output => do
      let mut written := 0
      repeat
        let bytes ← input.read 65536
        if bytes.size == 0 then break
        written := written + bytes.size
        ensure (written ≤ maxBytes) "Fetch exceeded the artifact size bound"
        output.write bytes
      output.flush

/-- A custom command receives NAME, SHA256 and a temporary destination as
separate arguments, without a shell. It must finish writing before returning.
Changing retrieval location does not change the artifact identity. -/
def file (options : Options) (artifact : Artifact) : IO FilePath := do
  ensure (!artifact.name.isEmpty && artifact.name != "." && artifact.name != ".." &&
    artifact.name.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
      ('0' ≤ c && c ≤ '9') || c == '_' || c == '-' || c == '.')) "Invalid artifact filename"
  ensure (artifact.sha256.length == 64 && artifact.sha256.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))) "Invalid artifact digest"
  ensure (artifact.bytes ≤ options.maxBytes) "Artifact exceeds the selected fetch bound"
  IO.FS.createDirAll options.cache
  let target := options.cache / (artifact.sha256 ++ "-" ++ artifact.name)
  if ← fileMatches target artifact then return target
  let temporary := options.cache / s!"{artifact.sha256}.tmp.{← IO.monoNanosNow}"
  try
    if let some source := options.source then
      let origin := source / artifact.name
      ensure (← fileMatches origin artifact) "Source artifact is missing or damaged"
      copyBounded origin temporary options.maxBytes
    else if let some command := options.command then
      let child ← IO.Process.spawn {cmd := command, args := options.arguments ++ #[artifact.name, artifact.sha256, temporary.toString]}
      ensure ((← child.wait) == 0) "Custom artifact fetch failed"
    else
      throw (IO.userError "Artifact is absent; choose shared storage or a custom fetch command")
    ensure (← fileMatches temporary artifact) "Fetched artifact has the wrong size or digest"
    IO.FS.rename temporary target
    return target
  catch error =>
    if ← temporary.pathExists then IO.FS.removeFile temporary
    throw error

end GoFormal.Audit.Fetch
