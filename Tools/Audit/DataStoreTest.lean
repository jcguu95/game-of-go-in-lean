import Tools.Audit.DataStore
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let root := repo.parent.get! / s!"dataset-store-test-{← IO.monoNanosNow}"
  let store := root / "shared-inputs"
  let first := root / "machine-a"
  let second := root / "machine-b"
  IO.FS.createDirAll first
  IO.FS.createDirAll second
  let options : GoFormal.Audit.Options := {repo, work := first, datasetDir := some store, diskGiB := 1}
  let ctx ← context options (← manifest options)
  let other ← context {options with work := second, jobs := 2, workers := 3} ctx.pin
  let key ← DataStore.key ctx #[] "black"
  ensure (key == (← DataStore.key other #[] "black")) "Dataset identity includes host/resource details"
  let input := first / "input.json"
  let output := second / "input.json"
  IO.FS.writeFile input "0123456789abcdef"
  DataStore.save ctx key input 4
  ensure (← DataStore.restore other key output 4) "Another workspace could not restore frozen input"
  ensure ((← IO.FS.readFile output) == "0123456789abcdef") "Chunk reassembly changed the producer input"
  let fetchScript := root / "fetch.sh"
  IO.FS.writeFile fetchScript "#!/bin/sh\nset -eu\ncp -- \"$1/$2\" \"$4\"\n"
  let customWork := root / "custom-fetch"
  let customOptions := {options with work := customWork, fetchCommand := some "/bin/sh", fetchArguments := #[fetchScript.toString, store.toString]}
  let custom ← context customOptions ctx.pin
  ensure (← DataStore.restore custom key (customWork / "input.json") 4)
    "Selected custom fetch route could not restore the dataset"
  ensure ((← IO.FS.readFile (customWork / "input.json")) == "0123456789abcdef")
    "Custom fetch changed the dataset"
  let different ← DataStore.key other #[] "white"
  ensure (!(← DataStore.restore other different output 4)) "Dataset crossed semantic contexts"
  for directory in #[store, second / "input-cache"] do
    for file in ← directory.readDir do
      if file.fileName.endsWith ".bin" then IO.FS.writeFile file.path "damaged chunk"
  ensure (!(← DataStore.restore other key output 4)) "Damaged cached/shared chunks were accepted"
  ensure ((← IO.FS.readFile output) == "0123456789abcdef") "Failed fetch replaced previously complete data"
  IO.FS.writeFile input ""
  DataStore.save ctx different input 4
  ensure (← DataStore.restore other different output 4) "Empty input chunk framing failed"
  ensure ((← IO.FS.readFile output).isEmpty) "Empty input restoration retained old bytes"
  IO.println s!"AUDIT_DATASET_STORE_TESTS_PASSED {root}"
