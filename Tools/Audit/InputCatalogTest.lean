import Tools.Audit.InputCatalog
open Lean System GoFormal.Audit

private def rejects (action : IO Unit) : IO Unit := do
  let rejected ← try action; pure false catch _ => pure true
  ensure rejected "Invalid external input was accepted"

def main : IO Unit := do
  let repo ← IO.currentDir
  let root := repo.parent.get! / s!"input-catalog-test-{← IO.monoNanosNow}"
  IO.FS.createDirAll root
  let options : GoFormal.Audit.Options := {repo, work := root / "work", size := 1, diskGiB := 1}
  let ctx ← context options (← manifest options)
  let payload := root / "black.json"
  IO.FS.writeFile payload "untrusted producer bytes"
  let artifact : Fetch.Artifact := {
    name := "black.json", sha256 := ← Hash.file payload,
    bytes := (← payload.metadata).byteSize.toNat}
  let catalog : InputCatalog.Catalog := {pin := ctx.pin, size := 1, points := 0, black := artifact}
  let path := root / "catalog.json"
  atomicJson path (toJson catalog)
  let output := root / "selected.json"
  InputCatalog.restore ctx path "black" output
  ensure ((← Hash.file output) == artifact.sha256) "Catalog transport changed bytes"
  rejects (InputCatalog.restore ctx path "white" output)
  atomicJson path (toJson {catalog with size := 2})
  rejects (InputCatalog.restore ctx path "black" output)
  atomicJson path (toJson {catalog with pin := Json.null})
  rejects (InputCatalog.restore ctx path "black" output)
  atomicJson path (toJson {catalog with black := {artifact with sha256 := String.ofList (List.replicate 64 '0')}})
  rejects (InputCatalog.restore ctx path "black" output)
  ensure ((← Hash.file output) == artifact.sha256) "Rejected input replaced a complete previous file"
  IO.println "AUDIT_INPUT_CATALOG_TESTS_PASSED"
