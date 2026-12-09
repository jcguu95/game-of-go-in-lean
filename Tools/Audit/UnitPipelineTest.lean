import Tools.Audit.UnitEmit
import Tools.Audit.Batches
import Tools.Audit.Pipeline

/-! A complete one-by-one Go fixture exercises closed raw data, exact-state
expansion, two independently saved range proofs, and the public draw theorem.
This is a pipeline test; the public audit still obtains its data from Rust. -/
namespace GoFormal.Audit.UnitPipelineTest
open Lean System

private def node (kind : String) (extra : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", toJson kind) :: extra)

private def fixture (winner : String) : Json :=
  let terminal := node "leaf"
  let choose := node "choose" [("action", toJson "pass"), ("children", toJson ([0] : List Nat))]
  let respond := node "respond_all" [("children", toJson ([[0], [0], []] : List (List Nat)))]
  let nodes := if winner == "black" then #[terminal, respond,
    node "choose" [("action", toJson "pass"), ("children", toJson ([1] : List Nat))]]
    else #[terminal, choose,
      node "respond_all" [("children", toJson ([[1], [0], []] : List (List Nat)))]]
  Json.mkObj [("local_nodes", toJson (#[terminal] : Array Json)),
    ("static_witnesses", toJson (#[] : Array Json)),
    ("certificates", toJson (#[Json.mkObj [("nodes", toJson nodes), ("root", toJson (2 : Nat))]] : Array Json))]

private def compile (repo : FilePath) (name : String) : IO String := do
  let output := repo / ".lake/build/lib/lean/GoFormal" / (name ++ ".olean")
  let result ← IO.Process.output {cmd := "lake", args := #["env", "lean", "-j2", "-o", output.toString, "GoFormal/" ++ name ++ ".lean"], cwd := some repo}
  ensure (result.exitCode == 0) (result.stdout ++ result.stderr)
  IO.print result.stdout
  return result.stdout

private def player (repo work : FilePath) (winner : String) (threshold : Int) : IO Unit := do
  let side := if winner == "black" then "Black" else "White"
  let data := fixture winner
  let raw := repo / "GoFormal" / s!"Audit{side}RawData.lean"
  Emit.rootDataFile data raw 1 winner #[]
  let _ ← compile repo s!"Audit{side}RawData"
  let units := repo / "GoFormal" / s!"Audit{side}Units.lean"
  let metadata := work / (side ++ "-units.json")
  let expansion := repo / "GoFormal" / s!"Audit{side}Expand.lean"
  UnitSource.expansionFile expansion units metadata 1 threshold winner 100 true
    "complete-go-fixture-v43" (some (work / (side ++ "-checkpoint"))) 2
  if (← IO.getEnv "GO_FORMAL_FIXTURE_PAUSE_CHECKPOINT") == some "1" then
    let body ← IO.FS.readFile expansion
    let callback := "(fun saved => ExpansionCheckpoint.commit store saved NodeData.encode)"
    ensure ((body.splitOn callback).length == 2) "Fixture checkpoint callback changed"
    IO.FS.writeFile expansion (body.replace callback
      "(fun saved => do ExpansionCheckpoint.commit store saved NodeData.encode; if saved.entries.size == 2 then IO.sleep 20000)")
  let result ← IO.Process.output {cmd := "lake", args := #["env", "lean", "-j2", "--run", expansion.toString], cwd := some repo}
  ensure (result.exitCode == 0) (result.stdout ++ result.stderr)
  IO.print result.stdout
  let first := ← Hash.file units
  let resumed ← IO.Process.output {cmd := "lake", args := #["env", "lean", "-j2", "--run", expansion.toString], cwd := some repo}
  ensure (resumed.exitCode == 0 && (resumed.stdout.splitOn "AUDIT_EXPANSION_RESUMED 4").length > 1 &&
    (← Hash.file units) == first) "Complete Go expansion checkpoint did not resume identically"
  IO.print resumed.stdout
  let _ ← compile repo s!"Audit{side}Units"
  let report ← jsonFile metadata
  let total ← asIO (report.getObjValAs? Nat "nodes")
  ensure (total == 4) "Unexpected one-by-one fixture size"
  let options : GoFormal.Audit.Options := {repo, work := work / side, jobs := 2, memoryGiB := 32, diskGiB := 1}
  IO.FS.createDirAll options.work
  let ctx ← context options (← manifest options)
  let mut ranges := #[]
  let mut batches := #[]
  for start in [0:total:2] do
    let count := min 2 (total - start)
    let name := s!"Audit{side}Range_{start}_{count}"
    let source := repo / "GoFormal" / (name ++ ".lean")
    UnitEmit.rangeFile source 1 threshold winner start count
    ranges := ranges.push (start, count)
    batches := batches.push ({name, source, artifact := repo / ".lake/build/lib/lean/GoFormal" / (name ++ ".olean"), inputs := #[raw, units], obligations := count} : ProofBatch)
  try compileBatches ctx repo batches catch error =>
    for batch in batches do
      for suffix in [".stdout.log", ".stderr.log"] do
        let path := options.work / "logs" / ("proof-batch-" ++ batch.name ++ suffix)
        if ← path.pathExists then
          let body ← IO.FS.readFile path
          IO.println ((body.drop (body.length - 8192)).toString)
    throw error
  let name := if winner == "black" then "AuditRoot" else "AuditWhiteRoot"
  UnitEmit.finalFile (repo / "GoFormal" / (name ++ ".lean")) 1 threshold winner ranges total
  let _ ← compile repo name
  pure ()

end GoFormal.Audit.UnitPipelineTest

open Lean System GoFormal.Audit
def main : IO Unit := do
  let repo ← IO.currentDir
  let work ← match ← IO.getEnv "GO_FORMAL_FIXTURE_WORK" with
    | some path => pure (FilePath.mk path)
    | none => pure (repo / s!"unit-pipeline-test-{← IO.monoNanosNow}")
  IO.FS.createDirAll work
  IO.println s!"AUDIT_FIXTURE_WORKSPACE {work}"
  (← IO.getStdout).flush
  UnitPipelineTest.player repo work "black" (-1)
  UnitPipelineTest.player repo work "white" 1
  let _ ← UnitPipelineTest.compile repo "SquareBoardDraw"
  let log ← UnitPipelineTest.compile repo "OneByOneDraw"
  let mut owners := #[]
  for side in ["Black", "White"] do
    for namespacePrefix in ["GoFormal.ImportedRoots.", "ImportedRoots."] do
      owners := owners.push (namespacePrefix ++ side ++ ".unit_root_state")
      for start in [0, 2] do
        owners := owners.push s!"{namespacePrefix}{side}.Range_{start}_2.checked"
  let axioms ← finalAxioms log "GoFormal.OneByOne.draw" true 0 owners
  atomicJson (work / "result.json") (Json.mkObj [("theorem", toJson "GoFormal.OneByOne.draw"),
    ("axioms", toJson axioms), ("status", toJson "passed")])
  IO.println s!"AUDIT_ONE_BY_ONE_UNIT_PIPELINE_PASSED; evidence={work}"
