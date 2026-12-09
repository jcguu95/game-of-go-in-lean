import Tools.Audit.Batches
open Lean System GoFormal.Audit

def main : IO Unit := do
  let repo ← IO.currentDir
  let work := repo.parent.get! / "assignment-options-test"
  let args := ["GoFormal/OneByOneDraw.lean", "GoFormal.OneByOne.draw",
    "--work-dir", work.toString, "--proof-store", (work / "store").toString,
    "--proof-phase", "nodes", "--proof-side", "black", "--partition-index", "1", "--partition-count", "3",
    "--unit-ordinal", "4"]
  let options ← parse args
  ensure (options.proofPhase == some "nodes" && options.proofSide == some "Black" && options.partitionIndex == 1 &&
    options.partitionCount == 3 && options.unitOrdinals == #[4]) "Assignment options changed"
  let batches : Array ProofBatch := (List.range 7).toArray.map fun i =>
    {name := s!"Range_{i}", source := ".", artifact := "out", inputs := #[], obligations := 2}
  let mut all : Array String := #[]
  for partition in [:3] do
    let selected ← assignedBatches {options with partitionIndex := partition, unitOrdinals := #[]} batches
    for batch in selected do
      ensure (!all.contains batch.name) "Partitions overlap"
      all := all.push batch.name
  ensure (all.size == batches.size && batches.all (fun batch => all.contains batch.name))
    "Partitions missed a proof batch"
  let selected ← assignedBatches { options with
      partitionIndex := 0
      partitionCount := 1
      unitOrdinals := #[4, 5, 4] } batches
  ensure (selected.map (·.name) == #["Range_2"]) "Single-unit selection failed or duplicated a batch"
  let empty ← assignedBatches { options with
      partitionIndex := 7
      partitionCount := 8
      unitOrdinals := #[] } batches
  ensure empty.isEmpty "Empty valid partition selected work"
  let rejected ← try
    let _ ← assignedBatches {options with unitOrdinals := #[14]} batches
    pure false
    catch _ => pure true
  ensure rejected "Unknown ordinal accepted"
  let rejected ← try
    let _ ← parse ["GoFormal/OneByOneDraw.lean", "GoFormal.OneByOne.draw", "--partition-count", "2"]
    pure false
    catch _ => pure true
  ensure rejected "Selection without partial phase could accept a theorem"
  IO.println "AUDIT_ASSIGNMENT_TESTS_PASSED"
