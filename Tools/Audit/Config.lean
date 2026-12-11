import Tools.Audit.Hash
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson

namespace GoFormal.Audit
open Lean System

def asIO {α : Type} : Except String α → IO α
  | .ok value => pure value
  | .error message => throw (IO.userError message)

def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def jsonFile (path : FilePath) : IO Json := do
  asIO (Json.parse (← IO.FS.readFile path))

def atomicJson (path : FilePath) (value : Json) : IO Unit := do
  let temporary := FilePath.mk (path.toString ++ s!".tmp.{← IO.monoNanosNow}")
  IO.FS.writeFile temporary (value.pretty ++ "\n")
  IO.FS.rename temporary path

def identity (path : FilePath) : IO Json := do
  let info ← path.metadata
  return Json.mkObj [("bytes", toJson info.byteSize.toNat), ("sha256", toJson (← Hash.file path))]

structure Options where
  repo : FilePath := "."
  work : FilePath := ".audit"
  mode : String := "full"
  jobs : Nat := 1
  /-- Independent proof compilations; each child has its own `jobs` budget. -/
  workers : Nat := 1
  /-- Shared, content-addressed proof artifacts. Data and checker identities bind reuse. -/
  proofStore : Option FilePath := none
  /-- Recheck the final theorem using an explicit manifest of retained compiled proofs. -/
  retainedProof : Option FilePath := none
  /-- Partial workers check one obligation class; only an unassigned run assembles the theorem. -/
  proofPhase : Option String := none
  proofSide : Option String := none
  partitionIndex : Nat := 0
  partitionCount : Nat := 1
  /-- Zero-based ordinals within each side and phase. A bounded enclosing batch is checked. -/
  unitOrdinals : Array Nat := #[]
  /-- Frozen untrusted producer inputs for cross-machine reuse. Defaults to a
  datasets subdirectory when an explicit proof store is selected. -/
  datasetDir : Option FilePath := none
  /-- Explicit frozen producer input; never a proof receipt. -/
  inputCatalog : Option FilePath := none
  /-- Optional blob retrieval command; manifests remain in the selected store. -/
  fetchCommand : Option String := none
  fetchArguments : Array String := #[]
  /-- Keep local proof modules after a successful complete audit. Interrupted
  audits retain checkpoints regardless of this setting. -/
  retainOleans : Bool := true
  memoryGiB : Nat := 256
  diskGiB : Nat := 500
  /-- Zero means no time limit. A positive limit is explicitly user-selected. -/
  hours : Nat := 0
  searchNodes : Nat := 2000000000
  exportNodes : Nat := 2000000000
  /-- Bound independently saved proof compilations; does not change the theorem. -/
  batchUnits : Nat := 500
  native : Bool := true
  size : Nat := 5
  targetModule : String := "FiveByFiveDraw"
  targetTheorem : String := "GoFormal.FiveByFive.draw"
  deriving Repr

def Options.moduleName (options : Options) : String := options.targetModule

def Options.theoremName (options : Options) : String := options.targetTheorem

def Options.withinTimeLimit (options : Options) (elapsedMs : Nat) : Bool :=
  options.hours == 0 || elapsedMs <= options.hours * 3600000

def Options.points (options : Options) : Int :=
  if options.size == 1 then 0 else if options.size == 2 then 1 else if options.size == 3 then 9 else if options.size == 4 then 2 else 25

private def positive (value : String) : IO Nat := do
  let some n := value.toNat? | throw (IO.userError s!"Expected positive integer, got {value}")
  ensure (n > 0) "Resource limits must be positive"
  return n

private def nonnegative (value : String) : IO Nat := do
  let some n := value.toNat? | throw (IO.userError s!"Expected nonnegative integer, got {value}")
  return n

private partial def parseFlags (options : Options) : List String → IO Options
  | [] => pure options
  | "--repo-dir" :: value :: rest => parseFlags {options with repo := value} rest
  | "--work-dir" :: value :: rest => parseFlags {options with work := value} rest
  | "--jobs" :: value :: rest => do parseFlags {options with jobs := ← positive value} rest
  | "--workers" :: value :: rest => do parseFlags {options with workers := ← positive value} rest
  | "--proof-phase" :: value :: rest => do
      ensure (value == "leaves" || value == "nodes") "Proof phase must be leaves or nodes"
      parseFlags {options with proofPhase := some value} rest
  | "--proof-side" :: value :: rest => do
      ensure (value == "black" || value == "white") "Proof side must be black or white"
      parseFlags {options with proofSide := some (if value == "black" then "Black" else "White")} rest
  | "--partition-index" :: value :: rest => do
      parseFlags {options with partitionIndex := ← nonnegative value} rest
  | "--partition-count" :: value :: rest => do
      parseFlags {options with partitionCount := ← positive value} rest
  | "--unit-ordinal" :: value :: rest => do
      parseFlags {options with unitOrdinals := options.unitOrdinals.push (← nonnegative value)} rest
  | "--proof-store" :: value :: rest => parseFlags {options with proofStore := some value} rest
  | "--retained-proof" :: value :: rest => parseFlags {options with retainedProof := some value} rest
  | "--dataset-dir" :: value :: rest => parseFlags {options with datasetDir := some value} rest
  | "--input-catalog" :: value :: rest => parseFlags {options with inputCatalog := some value} rest
  | "--fetch-command" :: value :: rest => do
      ensure (!value.isEmpty) "Fetch command must not be empty"
      parseFlags {options with fetchCommand := some value} rest
  | "--fetch-arg" :: value :: rest => parseFlags {options with fetchArguments := options.fetchArguments.push value} rest
  | "--proof-storage" :: "retain" :: rest => parseFlags {options with retainOleans := true} rest
  | "--proof-storage" :: "temporary" :: rest => parseFlags {options with retainOleans := false} rest
  | "--memory-gib" :: value :: rest => do parseFlags {options with memoryGiB := ← positive value} rest
  | "--disk-gib" :: value :: rest => do parseFlags {options with diskGiB := ← positive value} rest
  | "--hours" :: value :: rest => do
      let some hours := value.toNat? | throw (IO.userError "Expected nonnegative hours; zero disables the time limit")
      parseFlags {options with hours} rest
  | "--search-nodes" :: value :: rest => do parseFlags {options with searchNodes := ← positive value} rest
  | "--export-nodes" :: value :: rest => do parseFlags {options with exportNodes := ← positive value} rest
  | "--batch-units" :: value :: rest => do parseFlags {options with batchUnits := ← positive value} rest
  | "--plan" :: rest => do
    ensure (options.mode != "status") "Choose --plan or --status"
    parseFlags {options with mode := "plan"} rest
  | "--status" :: rest => do
    ensure (options.mode != "plan") "Choose --plan or --status"
    parseFlags {options with mode := "status"} rest
  | "--resume" :: rest => parseFlags options rest
  | "--mode" :: "native" :: rest => parseFlags {options with native := true} rest
  | "--mode" :: "kernel" :: rest => parseFlags {options with native := false} rest
  | flag :: _ => throw (IO.userError s!"Unknown or incomplete audit option {flag}")

private partial def canonical (path : FilePath) : IO FilePath := do
  if ← path.pathExists then return ← IO.FS.realPath path
  let some parent := path.parent | throw (IO.userError "Workspace has no existing ancestor")
  let some name := path.fileName | throw (IO.userError "Invalid workspace path")
  return (← canonical parent) / name

def parse (args : List String) : IO Options := do
  let file :: theoremName :: flags := args | throw (IO.userError "Expected filename and theorem name")
  let size ← if file == "GoFormal/OneByOneDraw.lean" && theoremName == "GoFormal.OneByOne.draw" then pure 1
    else if file == "GoFormal/TwoByTwoDraw.lean" && theoremName == "GoFormal.TwoByTwo.draw" then pure 2
    else if file == "GoFormal/ThreeByThreeDraw.lean" && theoremName == "GoFormal.ThreeByThree.draw" then pure 3
    else if file == "GoFormal/FourByFourDraw.lean" && theoremName == "GoFormal.FourByFour.draw" then pure 4
    else if file == "GoFormal/FiveByFiveDraw.lean" && theoremName == "GoFormal.FiveByFive.draw" then pure 5
    else throw (IO.userError "No certificate recipe for the requested file/theorem")
  let home := (← IO.getEnv "HOME").getD "."
  let work := (← IO.getEnv "GO_FORMAL_AUDIT_WORK_DIR").getD (home ++ s!"/.cache/go-formal/audit-{size}x{size}")
  let mut options : Options := {work := work, size := size, targetModule := (if size == 1 then "OneByOneDraw" else if size == 2 then "TwoByTwoDraw" else if size == 3 then "ThreeByThreeDraw" else if size == 4 then "FourByFourDraw" else "FiveByFiveDraw"), targetTheorem := theoremName}
  for (key, flag) in #[
    ("GO_FORMAL_AUDIT_JOBS", "--jobs"), ("GO_FORMAL_AUDIT_MEMORY_GIB", "--memory-gib"),
    ("GO_FORMAL_AUDIT_WORKERS", "--workers"), ("GO_FORMAL_AUDIT_PROOF_STORE", "--proof-store"),
    ("GO_FORMAL_AUDIT_RETAINED_PROOF", "--retained-proof"),
    ("GO_FORMAL_AUDIT_DISK_GIB", "--disk-gib"), ("GO_FORMAL_AUDIT_HOURS", "--hours")] do
    if let some value ← IO.getEnv key then options ← parseFlags options [flag, value]
  options ← parseFlags options flags
  ensure (options.partitionIndex < options.partitionCount) "Partition index must be smaller than partition count"
  ensure (options.proofPhase.isSome || (options.partitionCount == 1 && options.partitionIndex == 0 && options.unitOrdinals.isEmpty && options.proofSide.isNone))
    "Partition and ordinal selection require --proof-phase"
  if options.proofPhase.isSome then
    ensure (options.size < 5) "Partial proof assignments currently support 1x1-4x4"
    ensure options.proofStore.isSome "Partial workers require --proof-store for proof assembly"
  let current ← IO.currentDir
  let repo ← IO.FS.realPath (if options.repo.isAbsolute then options.repo else current / options.repo)
  let work ← canonical ((if options.work.isAbsolute then options.work else current / options.work).normalize)
  ensure (work != repo && !(work.toString.startsWith (repo.toString ++ "/")) &&
          !(repo.toString.startsWith (work.toString ++ "/"))) "Workspace must be outside the repository"
  let proofStore ← match options.proofStore with
    | none => pure none
    | some path => do
      let path ← canonical ((if path.isAbsolute then path else current / path).normalize)
      ensure (path != repo && !(path.toString.startsWith (repo.toString ++ "/")))
        "Proof storage must be outside the repository"
      pure (some path)
  let datasetDir ← match options.datasetDir with
    | none => pure none
    | some path => do
      let path ← canonical ((if path.isAbsolute then path else current / path).normalize)
      ensure (path != repo && !(path.toString.startsWith (repo.toString ++ "/")))
        "Dataset storage must be outside the repository"
      pure (some path)
  let inputCatalog ← match options.inputCatalog with
    | none => pure none
    | some path => pure (some (← IO.FS.realPath (if path.isAbsolute then path else current / path)))
  return {options with repo, work, proofStore, datasetDir, inputCatalog}

def manifest (options : Options) : IO Json := do
  let pin ← jsonFile (options.repo / "tools/sanko/AUDIT.json")
  let patch ← asIO (pin.getObjValAs? String "patch")
  let digest ← asIO (pin.getObjValAs? String "patch_sha256")
  ensure ((← Hash.file (options.repo / "tools/sanko" / patch)) == digest) "Exporter patch pin mismatch"
  let toolchain ← asIO (pin.getObjValAs? String "lean_toolchain")
  ensure ((← IO.FS.readFile (options.repo / "lean-toolchain")).trimAscii.copy == toolchain)
    "Lean toolchain pin mismatch"
  return pin

def resourcePlan (options : Options) (pin : Json) : Json := Json.mkObj [
  ("execute", toJson (options.mode == "full")), ("theorem", toJson options.theoremName),
  ("workspace", toJson options.work.toString), ("pin", pin), ("jobs", toJson options.jobs),
  ("independent_proof_workers", toJson options.workers),
  ("partial_proof_phase", toJson options.proofPhase), ("partial_proof_side", toJson options.proofSide),
  ("partition_index", toJson options.partitionIndex), ("partition_count", toJson options.partitionCount),
  ("unit_ordinals", toJson options.unitOrdinals),
  ("assignment_note", toJson "Partitions assign immutable proof batches by index modulo partition count, separately for each side/phase. Ordinals select enclosing batches, so additional obligations can be checked. Partial workers never accept the final theorem; rerun without assignment flags using the same proof store to import/check all modules and assemble it."),
  ("proof_store", toJson (options.proofStore.map FilePath.toString)),
  ("untrusted_input_catalog", toJson (options.inputCatalog.map FilePath.toString)),
  ("fetch_command", toJson options.fetchCommand),
  ("fetch_arguments", toJson options.fetchArguments),
  ("dataset_store", toJson ((options.datasetDir.orElse (fun _ => options.proofStore.map (· / "datasets"))).map FilePath.toString)),
  ("local_proof_storage", toJson (if options.retainOleans then "retain" else "temporary until complete acceptance")),
  ("proof_storage_warning", toJson "Retained proof modules can be very large; total size is unmeasured. --disk-gib bounds only the local workspace, not the external proof store. Temporary mode discards generated local proof modules after final acceptance; later resume/import rebuilds missing modules. An explicitly selected --proof-store still retains its bundles."),
  ("proof_batch_units", toJson options.batchUnits),
  ("requested_per_child_address_space_gib", toJson options.memoryGiB),
  ("address_space_limit_enforced", toJson (!System.Platform.isOSX)), ("workspace_disk_gib", toJson options.diskGiB),
  ("time_limit_enabled", toJson (decide (options.hours > 0))),
  ("total_hours_limit_not_estimate", if options.hours == 0 then Json.null else toJson options.hours),
  ("full_route_tested", toJson false),
  ("cpu_cores_planning", toJson (if options.size < 5 then "1–4 for small-board validation" else "32–64")), ("ram_gib_planning", toJson (if options.size < 5 then "unmeasured; small-board validation only" else "256–512; 512 preferred")),
  ("time_planning", toJson (if options.size < 5 then "unmeasured small-board end-to-end test" else "several days or longer; unmeasured, not an upper bound")),
  ("workers_note", toJson "--workers bounds independent proof children; --jobs bounds threads per child. Peak RAM and speed must be measured; CPU demand can reach workers × jobs."),
  ("stages", toJson #["generate strategy and leaves", "check leaf declarations",
    "check complete root", "check final theorem and axioms"])]

end GoFormal.Audit
