import Tools.Audit.Fetch
open Lean System GoFormal.Audit

private def rejects (action : IO Unit) : IO Unit := do
  let rejected ← try action; pure false catch _ => pure true
  ensure rejected "Expected artifact rejection"

def main : IO Unit := do
  let work : FilePath := s!"/tmp/audit-fetch-test-{← IO.monoNanosNow}"
  let origin := work / "origin"
  IO.FS.createDirAll origin
  let payload := "saved proof data".toUTF8
  IO.FS.writeBinFile (origin / "example.bin") payload
  let artifact : Fetch.Artifact := {name := "example.bin", sha256 := Hash.digest payload, bytes := payload.size}
  let options : Fetch.Options := {cache := work / "cache", source := some origin, maxBytes := 4096}
  let fetched ← Fetch.file options artifact
  ensure ((← IO.FS.readBinFile fetched) == payload) "Local fetch changed its data"
  ensure ((← Fetch.file options artifact) == fetched) "Cached identity changed"
  IO.FS.writeFile fetched "corrupt"
  let restored ← Fetch.file options artifact
  ensure ((← IO.FS.readBinFile restored) == payload) "Damaged cache was reused"
  rejects (do let _ ← Fetch.file {options with maxBytes := 1} artifact; pure ())
  rejects (do let _ ← Fetch.file options {artifact with name := "../escape"}; pure ())
  rejects (do let _ ← Fetch.file options {artifact with sha256 := Hash.digest "wrong".toUTF8}; pure ())
  let script := work / "fetch.sh"
  IO.FS.writeFile script "set -eu\ncp -- \"$1/$2\" \"$4\"\n"
  let custom : Fetch.Options := {cache := work / "custom", command := some "/bin/sh", arguments := #[script.toString, origin.toString], maxBytes := 4096}
  ensure ((← IO.FS.readBinFile (← Fetch.file custom artifact)) == payload)
    "Custom fetch did not use the common validator"
  rejects (do let _ ← Fetch.file {custom with cache := work / "missing", command := none} artifact; pure ())
  IO.println s!"AUDIT_FETCH_TESTS_PASSED; fixtures={work}"

