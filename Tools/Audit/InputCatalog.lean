import Tools.Audit.Runner
import Tools.Audit.Fetch

/-! A user-selected catalog supplies frozen, untrusted Rust output. Its hashes
bind transport bytes, not mathematical claims. Every supplied certificate must
still pass all Lean leaf/node checks and the final theorem's axiom audit. -/
namespace GoFormal.Audit.InputCatalog
open Lean System

structure Catalog where
  version : Nat := 1
  pin : Json
  size : Nat
  points : Int
  black : Fetch.Artifact
  white : Option Fetch.Artifact := none
  deriving ToJson, FromJson

def restore (ctx : Context) (catalogPath : FilePath) (side : String)
    (target : FilePath) : IO Unit := do
  let before ← identity catalogPath
  let catalog : Catalog ← asIO (fromJson? (← jsonFile catalogPath))
  ensure (catalog.version == 1 && catalog.pin == ctx.pin &&
    catalog.size == ctx.options.size && catalog.points == ctx.options.points)
    "Input catalog differs from the selected producer pin, board or score"
  let artifact ← if side == "black" then pure catalog.black else do
    ensure (side == "white") "Invalid catalog side"
    let some artifact := catalog.white | throw (IO.userError "Catalog lacks the white certificate")
    pure artifact
  let options : Fetch.Options := {
    cache := ctx.options.work / "catalog-cache",
    source := if ctx.options.fetchCommand.isSome then none else catalogPath.parent,
    command := ctx.options.fetchCommand, arguments := ctx.options.fetchArguments,
    maxBytes := ctx.options.diskGiB * 1024 ^ 3}
  let source ← Fetch.file options artifact
  IO.FS.createDirAll target.parent.get!
  let temporary := FilePath.mk (target.toString ++ s!".tmp.{← IO.monoNanosNow}")
  try
    IO.FS.withFile source .read fun input => IO.FS.withFile temporary .write fun output => do
      repeat
        let bytes ← input.read 65536
        if bytes.size == 0 then break
        output.write bytes
      output.flush
    ensure ((← identity catalogPath) == before && (← Hash.file temporary) == artifact.sha256 &&
      (← temporary.metadata).byteSize.toNat == artifact.bytes) "Catalog input changed during retrieval"
    IO.FS.rename temporary target
  catch error =>
    if ← temporary.pathExists then IO.FS.removeFile temporary
    throw error
  IO.println s!"AUDIT_CATALOG_INPUT {side} {artifact.bytes} bytes; untrusted input, all Lean checks required"
  (← IO.getStdout).flush

end GoFormal.Audit.InputCatalog
