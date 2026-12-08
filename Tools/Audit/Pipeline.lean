import Tools.Audit.Runner
import Tools.Audit.Emit

namespace GoFormal.Audit
open Lean System

def finalTheorem := "GoFormal.FiveByFive.draw"

private partial def collectSources (repo : FilePath) (pending : List String)
    (found : Array (String × FilePath)) : IO (Array (String × FilePath)) := do
  match pending with
  | [] => return found
  | name :: rest =>
    if found.any (fun item => item.1 == name) then return ← collectSources repo rest found
    let source := repo / "GoFormal" / ((name.replace "." "/") ++ ".lean")
    let body ← IO.FS.readFile source
    let mut imports := []
    for line in body.splitOn "\n" do
      if line.startsWith "import GoFormal." then
        imports := imports ++ [(line.drop 16).toString.trimAscii.copy]
    collectSources repo (imports ++ rest) (found.push (name, source))

private def output (command : String) (args : Array String) (cwd : FilePath) : IO String := do
  let result ← IO.Process.output {cmd := command, args, cwd := some cwd}
  ensure (result.exitCode == 0) s!"Metadata command failed: {command} {args}: {result.stderr}"
  return result.stdout.trimAscii.copy

/-- Lean 4.37 records each native evaluation as a generated axiom. Accept only
the obligation names emitted by this recipe, within the actual witness count. -/
def nativeAxiomAllowed (name : String) (leafCount : Nat) : Bool := Id.run do
  -- `#print axioms` marks inaccessible private names with a trailing dagger.
  let name := if name.endsWith "✝" then (name.dropEnd 1).toString else name
  let parts := name.splitOn "._native.native_decide.ax_"
  if parts.length != 2 then return false
  let some counter := parts[1]!.toNat? | return false
  if counter == 0 then return false
  let axiomOwner := parts[0]!
  let stem := axiomOwner.splitOn "." |>.getLast!
  if axiomOwner != stem && axiomOwner != "ImportedRoots." ++ stem &&
      axiomOwner != "GoFormal.ImportedRoots." ++ stem &&
      !axiomOwner.startsWith "_private.GoFormal.AuditRoot." then return false
  if stem == "audit_root_checked" || stem == "audit_white_root_checked" then return true
  for start in ["pure_valid_", "local_checked_"] do
    if stem.startsWith start then
      if let some index := (stem.drop start.length).toString.toNat? then
        return decide (index < leafCount)
  return false

def finalAxioms (log : String) (theoremName := finalTheorem)
    (native := false) (leafCount := 0) : IO (Array String) := do
  ensure ((log.splitOn "sorryAx").length ≤ 1 && (log.splitOn "error:").length ≤ 1)
    "Final proof contains sorry or a compiler error"
  let header := "'" ++ theoremName ++ "' depends on axioms:"
  let emptyHeader := "'" ++ theoremName ++ "' does not depend on any axioms"
  let lines := log.splitOn "\n"
  let selected := lines.filter fun line => line.startsWith header || line.startsWith emptyHeader
  ensure (selected.length == 1) "Missing or repeated final theorem axiom audit"
  if selected.head! == emptyHeader then return #[]
  let parts := log.splitOn header
  ensure (parts.length == 2) "Malformed axiom report header"
  let tail := parts[1]!.trimAscii.copy
  ensure (tail.startsWith "[") "Missing axiom list"
  let closed := tail.splitOn "]"
  ensure (closed.length ≥ 2) "Unclosed axiom list"
  let body := (closed.head!.drop 1).toString
  let names := (body.splitOn ",").map (fun name => name.trimAscii.copy) |>.filter (· != "")
  let allowed := ["propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"]
  ensure (names.all fun name => allowed.contains name ||
    (native && nativeAxiomAllowed name leafCount)) "Unexpected final theorem axioms"
  return names.toArray

/-- Internal mode, run in a resource-limited Lean child rather than retaining the
complete JSON in the orchestration process. It never runs the proof checker. -/
def emitRoot (input source metadata : FilePath) (native : Bool) (size := 5) (threshold : Int := 49) (winner := "black") : IO Unit := do
  let before ← identity input
  let data ← jsonFile input
  let sha ← asIO (before.getObjValAs? String "sha256")
  let counts ← Emit.file data sha source native size threshold winner
  ensure ((← identity input) == before) "Certificate changed during import"
  atomicJson metadata (Json.mkObj [("counts", counts), ("certificate", before),
    ("source", ← identity source)])

/-- Generate outside the source repository, then compile actual checker proofs
and the checked-in final theorem. Producer output remains untrusted. -/
def full (options : Options) (pin : Json) : IO Unit := do
  IO.FS.createDirAll options.work
  IO.FS.withFile (options.work / "audit.lock") .append fun lock => do
    ensure (← lock.tryLock) "Another audit uses this workspace; inspect --status"
    let previous := options.work / "audit-report.json"
    if ← previous.pathExists then
      IO.FS.rename previous (options.work / s!"previous-audit-report-{← IO.monoNanosNow}.json")
    let ctx ← context options pin
    let sources ← collectSources options.repo
      ["SankoRootCertificate", "TerminalRootCertificate", "KomiStrategy", "AreaUpperStrategy", "GoGameResult"] #[]
    let project := options.work / "lean-project"
    IO.FS.createDirAll (project / "GoFormal")
    for (name, source) in sources do
      let target := project / "GoFormal" / ((name.replace "." "/") ++ ".lean")
      IO.FS.createDirAll target.parent.get!
      IO.FS.writeFile target (← IO.FS.readFile source)
    let toolchain ← asIO (pin.getObjValAs? String "lean_toolchain")
    let rustVersion ← asIO (pin.getObjValAs? String "rust_toolchain")
    let mathlib ← asIO (pin.getObjValAs? String "mathlib_revision")
    IO.FS.writeFile (project / "lean-toolchain") (toolchain ++ "\n")
    IO.FS.writeFile (project / "lakefile.toml")
      ("name = \"go-formal-audit\"\nversion = \"0.1.0\"\nallowNonModules = true\nmoreLeanArgs = [\"-j" ++ toString options.jobs ++ "\"]\n[[require]]\nname = \"mathlib\"\ngit = \"https://github.com/leanprover-community/mathlib4\"\nrev = \"" ++ mathlib ++ "\"\n[[lean_lib]]\nname = \"GoFormal\"\n")
    let sourcePaths := sources.map Prod.snd
    let rustSource := options.repo / "vendor/sanko"
    if !(← (rustSource / ".git").pathExists) then
      let _ ← stage ctx "initialize-rust-submodule" "git"
        #["submodule", "update", "--init", "vendor/sanko"] options.repo
    let revision ← asIO (pin.getObjValAs? String "revision")
    ensure ((← output "git" #["rev-parse", "HEAD"] rustSource) == revision)
      "Rust submodule gitlink differs from audit pin"
    ensure ((← output "git" #["status", "--porcelain"] rustSource).isEmpty)
      "Rust submodule must be clean; exporter patch belongs in the external copy"
    let producer := options.work / "producer"
    if !(← (producer / ".git").pathExists) then
      let _ ← stage ctx "git-init" "git" #["init", producer.toString] options.work
    let head ← IO.Process.output {cmd := "git", args := #["rev-parse", "HEAD"], cwd := some producer}
    if head.exitCode != 0 || head.stdout.trimAscii.copy != revision then
      let _ ← stage ctx "git-fetch" "git" #["fetch", "--depth=1", rustSource.toString, revision] producer
      let _ ← stage ctx "git-checkout" "git" #["checkout", "--detach", revision] producer
    let patchName ← asIO (pin.getObjValAs? String "patch")
    let patch := options.repo / "tools/sanko" / patchName
    let patchSha ← asIO (pin.getObjValAs? String "patch_sha256")
    let patchStamp := producer / ".git/audit-patch-sha256"
    if ← patchStamp.pathExists then
      ensure ((← IO.FS.readFile patchStamp).trimAscii.copy == patchSha) "Existing exporter patch pin differs"
    else
      let _ ← stage ctx "exporter-patch" "git" #["apply", patch.toString] producer #[] #[patch]
      IO.FS.writeFile patchStamp (patchSha ++ "\n")
    let rustReady ← IO.Process.output {cmd := "rustup", args := #["run", rustVersion, "rustc", "--version"]}
    if rustReady.exitCode != 0 then
      let _ ← stage ctx "rust-toolchain" "rustup"
        #["toolchain", "install", rustVersion, "--profile", "minimal", "--no-self-update"] options.work
    else
      ensure ((rustReady.stdout.splitOn ("rustc " ++ rustVersion)).length > 1) "Cached Rust version mismatch"
    let leanReady ← IO.Process.output {cmd := "elan", args := #["run", toolchain, "lean", "--version"]}
    if leanReady.exitCode != 0 then
      let _ ← stage ctx "lean-toolchain" "elan" #["toolchain", "install", toolchain] options.work
    else
      ensure ((leanReady.stdout.splitOn "4.37.0-rc1").length > 1) "Cached Lean version mismatch"
    let lake := #["run", toolchain, "lake"]
    let _ ← stage ctx "lake-update" "env" (#["MATHLIB_NO_CACHE_ON_UPDATE=1", "elan"] ++ lake ++ #["update"]) project
    let mut mathlibImports : Array String := #[]
    for (_, source) in sources do
      for line in (← IO.FS.readFile source).splitOn "\n" do
        if line.startsWith "import Mathlib." then
          let name := (line.drop 7).toString.trimAscii.copy
          if !mathlibImports.contains name then mathlibImports := mathlibImports.push name
    let mut needCache := false
    for name in mathlibImports do
      let artifact := project / ".lake/packages/mathlib/.lake/build/lib/lean" /
        ((name.replace "." "/") ++ ".olean")
      if !(← artifact.pathExists) then needCache := true
    if needCache then
      let _ ← stage ctx "mathlib-cache" "elan" (lake ++ #["exe", "cache", "get"] ++ mathlibImports) project
    else
      showProgress ctx.progress options "♻️ Existing Mathlib imports found; proceeding to dependency build"
    let _ ← stage ctx "proof-dependencies" "elan" (lake ++ #["build", "GoFormal.SankoRootCertificate",
      "GoFormal.TerminalRootCertificate", "GoFormal.KomiStrategy", "GoFormal.AreaUpperStrategy"]) project #[] sourcePaths
    let listed ← output "git" #["ls-files", "crates/sanko-core", "crates/sanko-search"] producer
    let rustInputs := ((listed.splitOn "\n").filter (·.endsWith ".rs")).toArray.map (fun (name : String) => producer / name)
    let exporterSource := producer / "crates/sanko-search/examples/export_certificate.rs"
    let rustFiles := rustInputs.push exporterSource
    let build := options.work / "producer-build"
    IO.FS.createDirAll build
    let rust := #["run", rustVersion, "rustc", "--edition=2024", "-C", "opt-level=3", "-C",
      "codegen-units=1", "-C", "panic=abort", "-C", "target-cpu=native"]
    let core := build / "libsanko_core.rlib"
    let search := build / "libsanko_search.rlib"
    let exporter := build / "export_certificate"
    let _ ← stage ctx "rust-core" "rustup" (rust ++ #["--crate-name", "sanko_core", "--crate-type", "rlib",
      "crates/sanko-core/src/lib.rs", "-o", core.toString]) producer #[core] rustFiles
    let _ ← stage ctx "rust-search" "rustup" (rust ++ #["--crate-name", "sanko_search", "--crate-type", "rlib",
      "crates/sanko-search/src/lib.rs", "--extern", "sanko_core=" ++ core.toString,
      "-L", "dependency=" ++ build.toString, "-o", search.toString]) producer #[search] (rustFiles.push core)
    let _ ← stage ctx "rust-exporter" "rustup" (rust ++ #["crates/sanko-search/examples/export_certificate.rs",
      "--extern", "sanko_core=" ++ core.toString, "--extern", "sanko_search=" ++ search.toString,
      "-L", "dependency=" ++ build.toString, "-o", exporter.toString]) producer #[exporter]
      ((rustFiles.push core).push search)
    let certificate := options.work / "certificate.json"
    ctx.progress.modify fun s => {s with phase := "generate"}
    let _ ← stage ctx "generate-root-and-leaves" exporter.toString
      #[toString options.size, toString options.size, toString (2 * options.points - 1), certificate.toString, if options.size == 4 then "--no-static" else "--regions", "--static-witnesses",
        s!"--threads={options.jobs}", s!"--nodes={options.searchNodes}", s!"--export-nodes={options.exportNodes}"]
      producer #[certificate] #[exporter]
    let generated := project / "GoFormal/AuditRoot.lean"
    let metadata := options.work / "generated-input.json"
    ctx.progress.modify fun s => {s with phase := "prepare"}
    let self ← IO.appPath
    let _ ← stage ctx "emit-root-and-leaf-checks" self.toString
      #["--emit-root", certificate.toString, generated.toString, metadata.toString,
        if options.native then "native" else "kernel", toString options.size, toString (2 * options.points - 1), "black"] options.work #[generated, metadata] #[certificate]
    let data ← jsonFile metadata
    observe ctx.progress options ("AUDIT_GENERATED_COUNTS " ++ (data.getObjValD "counts").compress)
    let artifactDir := project / ".lake/build/lib/lean/GoFormal"
    IO.FS.createDirAll artifactDir
    let rootArtifact := artifactDir / "AuditRoot.olean"
    let _ ← stage ctx "lean-root-and-all-leaves" "elan"
      (lake ++ #["env", "lean", s!"-j{options.jobs}", "-o", rootArtifact.toString, "GoFormal/AuditRoot.lean"])
      project #[rootArtifact] (sourcePaths.push generated)
    let mut finalInputs := sourcePaths.push generated |>.push rootArtifact
    let mut whiteData := Json.null
    if options.points != Int.ofNat (options.size * options.size) then
      let whiteCertificate := options.work / "white-certificate.json"
      let _ ← stage ctx "generate-white-root" exporter.toString
        #[toString options.size, toString options.size, toString (2 * options.points + 1), whiteCertificate.toString, "--no-static", "--static-witnesses",
          s!"--threads={options.jobs}", s!"--nodes={options.searchNodes}", s!"--export-nodes={options.exportNodes}"]
        producer #[whiteCertificate] #[exporter]
      let whiteSource := project / "GoFormal/AuditWhiteRoot.lean"
      let whiteMetadata := options.work / "generated-white-input.json"
      let _ ← stage ctx "emit-white-root" self.toString
        #["--emit-root", whiteCertificate.toString, whiteSource.toString, whiteMetadata.toString,
          if options.native then "native" else "kernel", toString options.size, toString (2 * options.points + 1), "white"]
        options.work #[whiteSource, whiteMetadata] #[whiteCertificate]
      whiteData ← jsonFile whiteMetadata
      observe ctx.progress options ("AUDIT_GENERATED_COUNTS " ++ (whiteData.getObjValD "counts").compress)
      let whiteArtifact := artifactDir / "AuditWhiteRoot.olean"
      let _ ← stage ctx "lean-white-root" "elan"
        (lake ++ #["env", "lean", s!"-j{options.jobs}", "-o", whiteArtifact.toString, "GoFormal/AuditWhiteRoot.lean"])
        project #[whiteArtifact] (sourcePaths.push whiteSource)
      finalInputs := (finalInputs.push whiteSource).push whiteArtifact
    else
      let whiteSource := project / "GoFormal/AuditWhiteRoot.lean"
      IO.FS.writeFile whiteSource
        s!"import GoFormal.AreaUpperStrategy\nimport GoFormal.GameValue\nnamespace GoFormal.ImportedRoots\ntheorem audit_white_bound : WhiteCanLimitTo Rules.sanko (State.initial : State {options.size} {options.size}) {options.points} :=\n  WhiteCanLimitTo.of_certificate rfl (State.area_upper_certificate (State.initial : State {options.size} {options.size}) rfl)\nend GoFormal.ImportedRoots\n"
      let whiteArtifact := artifactDir / "AuditWhiteRoot.olean"
      let _ ← stage ctx "lean-white-root" "elan"
        (lake ++ #["env", "lean", s!"-j{options.jobs}", "-o", whiteArtifact.toString, "GoFormal/AuditWhiteRoot.lean"])
        project #[whiteArtifact] (sourcePaths.push whiteSource)
      finalInputs := (finalInputs.push whiteSource).push whiteArtifact
    let sharedSource := options.repo / "GoFormal/SquareBoardDraw.lean"
    IO.FS.writeFile (project / "GoFormal/SquareBoardDraw.lean") (← IO.FS.readFile sharedSource)
    if options.moduleName != "SquareBoardDraw" then
      let sharedArtifact := artifactDir / "SquareBoardDraw.olean"
      let _ ← stage ctx "lean-shared-result" "elan"
        (lake ++ #["env", "lean", s!"-j{options.jobs}", "-o", sharedArtifact.toString, "GoFormal/SquareBoardDraw.lean"])
        project #[sharedArtifact] (finalInputs.push sharedSource)
      finalInputs := (finalInputs.push sharedSource).push sharedArtifact
    let finalSource := options.repo / "GoFormal" / (options.moduleName ++ ".lean")
    IO.FS.writeFile (project / "GoFormal" / (options.moduleName ++ ".lean")) (← IO.FS.readFile finalSource)
    let finalArtifact := artifactDir / (options.moduleName ++ ".olean")
    let log ← stage ctx "lean-unconditional-result" "elan"
      (lake ++ #["env", "lean", s!"-j{options.jobs}", "-o", finalArtifact.toString, "GoFormal/" ++ options.moduleName ++ ".lean"])
      project #[finalArtifact] (finalInputs.push finalSource)
    let leafCount ← asIO ((data.getObjValD "counts").getObjValAs? Nat "leaves")
    let axioms ← finalAxioms log options.theoremName options.native leafCount
    let report := Json.mkObj [("status", toJson "passed"), ("theorem", toJson options.theoremName),
      ("unconditional", toJson true), ("pin", pin), ("axioms", toJson axioms),
      ("certificate", ← identity certificate), ("generated_inputs", data), ("white_generated_inputs", whiteData),
      ("final_source", ← identity finalSource), ("final_artifact", ← identity finalArtifact),
      ("dependency_sources", ← fingerprint sourcePaths), ("proof_context", toJson project.toString)]
    atomicJson (options.work / "audit-report.json") report
    atomicJson (options.work / "audit-state.json") (Json.mkObj [
      ("timestamp_utc", toJson (← timestamp)), ("full_proof_accepted", toJson true)])
    lock.flush -- Keep the lock handle alive throughout the entire audit.
    IO.println s!"✅ FULL PROOF ACCEPTED: {options.theoremName}; report={options.work / "audit-report.json"}"

end GoFormal.Audit
