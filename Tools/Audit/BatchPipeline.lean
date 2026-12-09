import Tools.Audit.Batches
import Tools.Audit.UnitSource
import Tools.Audit.Manifest

/-! Bounded proof compilations for one player's fixed producer certificate.
This prepares untrusted data, saves independently checked ranges, and imports
their proofs into a final strategy theorem. A receipt alone proves nothing. -/
namespace GoFormal.Audit.BatchPipeline
open Lean System

structure Result where
  metadata : Json
  inputs : Array FilePath
  nativeOwners : Array String

def toolModules : Array String :=
  #["Hash", "Config", "Emit", "Units", "Manifest", "ExpandUnits", "RenderState", "StateData", "NodeData", "ExpansionCheckpoint", "UnitSource", "UnitEmit"]

private def compile (ctx : Context) (project : FilePath) (name : String)
    (inputs : Array FilePath) : IO FilePath := do
  let toolchain ← asIO (ctx.pin.getObjValAs? String "lean_toolchain")
  let source := project / "GoFormal" / (name ++ ".lean")
  let artifact := project / ".lake/build/lib/lean/GoFormal" / (name ++ ".olean")
  let _ ← stage ctx ("compile-" ++ name) "elan"
    #["run", toolchain, "lake", "env", "lean", s!"-j{ctx.options.jobs}", "-o", artifact.toString, source.toString]
    project #[artifact] (inputs.push source)
  return artifact

/-- Run from the public audit's locked workspace. The leaf inventory and unit
table are fixed before checking their ranges. Success means the actual strategy
module compiled; the caller still checks the final game theorem and axioms. -/
def run (ctx : Context) (project certificate : FilePath) (winner : String)
    (threshold : Int) (theoryInputs : Array FilePath) (batchSize := 500) : IO Result := do
  ensure (batchSize > 0 && (winner == "black" || winner == "white")) "Invalid proof assignment"
  let before ← identity certificate
  let data ← jsonFile certificate
  let counts ← Emit.validate data ctx.options.size threshold winner
  let leaves ← asIO (counts.getObjValAs? Nat "leaves")
  let side := if winner == "white" then "White" else "Black"
  if let some selected := ctx.options.proofSide then
    if selected != side then
      return {
        metadata := Json.mkObj [("counts", counts), ("partial", toJson true),
          ("skipped_side", toJson side), ("full_proof_accepted", toJson false)]
        inputs := theoryInputs.push certificate
        nativeOwners := #[] }
  let toolchain ← asIO (ctx.pin.getObjValAs? String "lean_toolchain")
  let artifactDir := project / ".lake/build/lib/lean/GoFormal"
  IO.FS.createDirAll artifactDir
  observe ctx.progress ctx.options ("AUDIT_GENERATED_COUNTS " ++ counts.compress)
  let started ← IO.monoMsNow
  ctx.progress.modify fun state => {state with phase := "leaves", phaseStartMs := started, position := 0, assignedObligations := none, leavesProcessed := false, leafProofsAccepted := false, rootAccepted := false}
  IO.println s!"🌳 {side} strategy generated: {counts.compress}; checking {leaves} leaf witnesses before exact-state node obligations"
  (← IO.getStdout).flush
  let inputContext := Hash.digest (← ProofStore.key ctx project certificate theoryInputs).compress.toUTF8
  let witnessData ← asIO (data.getObjValAs? (Array Json) "static_witnesses")
  let leafInventory ← Units.saveRecords (ctx.options.work / s!"{side}-leaf-packs") inputContext leaves fun i => do
    let payload := (Json.mkObj [("ordinal", toJson i), ("witness", witnessData[i]!)]).compress.toUTF8
    pure ({kind := "leaf", payload} : Units.Record)
  IO.println s!"AUDIT_LEAF_MANIFEST {leafInventory.identity} {leafInventory.count} witnesses; {leafInventory.packs.size} packs"
  (← IO.getStdout).flush
  let mut inputs := theoryInputs.push certificate
  let mut leafModules := #[]
  if leaves > 0 then
    let pool := project / "GoFormal/AuditLocalPrograms.lean"
    Emit.poolFile data pool ctx.options.size
    let artifact ← compile ctx project "AuditLocalPrograms" inputs
    inputs := (inputs.push pool).push artifact
    let mut batches := #[]
    for batchIndex in [0:(leaves + batchSize - 1) / batchSize] do
      let start := batchIndex * batchSize
      let count := min batchSize (leaves - start)
      let name := s!"AuditBlackLeafBatch_{start}_{count}"
      let source := project / "GoFormal" / (name ++ ".lean")
      Emit.leafBatchFile data source ctx.options.size start count ctx.options.native
      leafModules := leafModules.push ("GoFormal." ++ name)
      batches := batches.push ({name, source, artifact := artifactDir / (name ++ ".olean"), inputs, obligations := count} : ProofBatch)
    if ctx.options.proofPhase == some "leaves" then
      compileAssignedBatches ctx project "leaves" side inputContext batches
    else
      compileBatches ctx project batches
    if ctx.options.proofPhase != some "leaves" then
      for batch in batches do inputs := (inputs.push batch.source).push batch.artifact
  if ctx.options.proofPhase == some "leaves" then
    if leaves == 0 then compileAssignedBatches ctx project "leaves" side inputContext #[]
    ensure ((← identity certificate) == before) "Certificate changed during partial audit"
    return {
      metadata := Json.mkObj [("counts", counts), ("partial", toJson true),
        ("phase", toJson "leaves"), ("full_proof_accepted", toJson false)]
      inputs := inputs
      nativeOwners := #[] }
  ctx.progress.modify fun state => {state with position := leaves, leavesProcessed := true, leafProofsAccepted := true, phase := "node-data"}
  let rawName := s!"Audit{side}RawData"
  let raw := project / "GoFormal" / (rawName ++ ".lean")
  Emit.rootDataFile data raw ctx.options.size winner leafModules
  let rawArtifact ← compile ctx project rawName inputs
  inputs := (inputs.push raw).push rawArtifact
  let units := project / "GoFormal" / s!"Audit{side}Units.lean"
  let metadata := ctx.options.work / s!"{side}-expanded-units.json"
  let expansion := project / "GoFormal" / s!"Audit{side}Expand.lean"
  let checkpointDirectory := (ctx.options.datasetDir.orElse
    (fun _ => ctx.options.proofStore.map (· / "datasets"))).map
    (fun directory => directory / "expansion" / inputContext / side)
  UnitSource.expansionFile expansion units metadata ctx.options.size threshold winner
    ctx.options.exportNodes ctx.options.native inputContext checkpointDirectory ctx.options.batchUnits
  let _ ← stage ctx ("expand-" ++ side ++ "-exact-states") "elan"
    #["run", toolchain, "lake", "env", "lean", s!"-j{ctx.options.jobs}", "--run", expansion.toString]
    project #[units, metadata] (inputs.push expansion)
  let expanded ← jsonFile metadata
  let total ← asIO (expanded.getObjValAs? Nat "nodes")
  ensure (total > 0) "Empty exact-state obligation inventory"
  let started ← IO.monoMsNow
  ctx.progress.modify fun state => {state with phase := "unit-nodes", phaseStartMs := started, exactNodes := some total, nodePosition := 0}
  let unitsArtifact ← compile ctx project s!"Audit{side}Units" inputs
  inputs := (inputs.push units).push unitsArtifact
  IO.println s!"🔎 {side} checking {total} exact-state node obligations; leaf witnesses already checked"
  (← IO.getStdout).flush
  let mut ranges := #[]
  let mut batches := #[]
  let mut owners := #[s!"GoFormal.ImportedRoots.{side}.unit_root_state", s!"ImportedRoots.{side}.unit_root_state"]
  for batchIndex in [0:(total + batchSize - 1) / batchSize] do
    let start := batchIndex * batchSize
    let count := min batchSize (total - start)
    let name := s!"Audit{side}Range_{start}_{count}"
    let source := project / "GoFormal" / (name ++ ".lean")
    UnitSource.rangeFile source ctx.options.size threshold winner start count ctx.options.native
    ranges := ranges.push (start, count)
    batches := batches.push ({name, source, artifact := artifactDir / (name ++ ".olean"), inputs, obligations := count} : ProofBatch)
    owners := owners.push s!"GoFormal.ImportedRoots.{side}.Range_{start}_{count}.checked"
    owners := owners.push s!"ImportedRoots.{side}.Range_{start}_{count}.checked"
  if ctx.options.proofPhase == some "nodes" then
    compileAssignedBatches ctx project "nodes" side inputContext batches
    ensure ((← identity certificate) == before) "Certificate changed during partial audit"
    return {
      metadata := Json.mkObj [("counts", counts), ("expanded_units", expanded),
        ("partial", toJson true), ("phase", toJson "nodes"), ("full_proof_accepted", toJson false)]
      inputs := inputs
      nativeOwners := owners }
  compileBatches ctx project batches
  for batch in batches do inputs := (inputs.push batch.source).push batch.artifact
  let finalName := if winner == "white" then "AuditWhiteRoot" else "AuditRoot"
  let finalSource := project / "GoFormal" / (finalName ++ ".lean")
  UnitSource.finalFile finalSource ctx.options.size threshold winner ranges total
  let artifact ← compile ctx project finalName inputs
  ctx.progress.modify fun state => {state with rootAccepted := true, phase := "final"}
  ensure ((← identity certificate) == before) "Certificate changed during audit"
  let report := Json.mkObj [("counts", counts), ("expanded_units", expanded), ("certificate", before),
    ("source", ← identity finalSource), ("strategy_artifact", ← identity artifact)]
  atomicJson (ctx.options.work / s!"{side}-checked-strategy.json") report
  return {metadata := report, inputs := (inputs.push finalSource).push artifact, nativeOwners := owners}

end GoFormal.Audit.BatchPipeline
