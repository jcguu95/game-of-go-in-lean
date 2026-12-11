import Tools.Audit.Pipeline

/-! Explicit compiled-proof reuse. A retained manifest is untrusted input: its
complete dependency identities are checked before Lean imports either root.
The current public final sources are compiled again and the normal axiom policy
is applied. No previous acceptance report is used as a proof. -/
namespace GoFormal.Audit.Retained
open Lean System

private def field (json : Json) (name : String) : IO String :=
  asIO (json.getObjValAs? String name)

private def records (json : Json) (name : String) : IO (Array Json) :=
  asIO (json.getObjValAs? (Array Json) name)

private def digestValid (sha : String) : Bool :=
  sha.length == 64 && sha.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

private def moduleValid (name : String) : Bool :=
  (name.startsWith "GoFormal/" || name.startsWith "Tools/Audit/") &&
    (name.endsWith ".olean" || name.endsWith ".olean.private" || name.endsWith ".olean.server") &&
    name.toList.all (fun c => c.isAlphanum || c == '/' || c == '_' || c == '.') &&
    !(name.splitOn "/").any (fun part => part.isEmpty || part == "." || part == "..")

private def sameIdentity (a b : Json) : Bool :=
  a.getObjValD "sha256" == b.getObjValD "sha256" && a.getObjValD "bytes" == b.getObjValD "bytes"

private def checkRecord (record : Json) : IO String := do
  let path ← field record "path"
  let sha ← field record "sha256"
  let bytes ← asIO (record.getObjValAs? Nat "bytes")
  ensure (digestValid sha) "Invalid retained SHA-256"
  ensure ((FilePath.mk path).isAbsolute && !path.toList.any (fun c => c == '\n' || c == '\r' || c == '\\'))
    "Invalid retained artifact path"
  ensure ((← (FilePath.mk path).metadata).byteSize.toNat == bytes) s!"Retained artifact byte count mismatch: {path}"
  return sha ++ "  " ++ path ++ "\n"

private def checkReceipt (receipt : Json) (files : Std.HashMap String Json) : IO Unit := do
  ensure (receipt.getObjValD "version" == toJson (1 : Nat)) "Unsupported retained receipt"
  let key := receipt.getObjValD "key"
  let pin := key.getObjValD "pin"
  ensure (pin.getObjValD "lean_toolchain" == toJson "leanprover/lean4:v4.37.0-rc1" &&
    pin.getObjValD "mathlib_revision" == toJson "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52")
    "Retained receipt toolchain/Mathlib mismatch"
  let module ← field key "module"
  ensure (module.startsWith "project/GoFormal/" && module.endsWith ".lean") "Invalid retained receipt module"
  let main := (module.drop 8).toString.dropEnd 5 |>.toString
  let artifacts ← records receipt "files"
  ensure (!artifacts.isEmpty) "Retained receipt has no compiled artifact"
  let mut suffixes : Array String := #[]
  for item in artifacts do
    let suffix ← field item "suffix"
    ensure (#["", ".private", ".server"].contains suffix && !suffixes.contains suffix) "Invalid retained companion"
    suffixes := suffixes.push suffix
    let name := main ++ ".olean" ++ suffix
    let some actual := files[name]?
      | throw (IO.userError s!"Missing retained receipt artifact: {name}")
    ensure (sameIdentity actual (item.getObjValD "artifact")) s!"Retained receipt artifact mismatch: {name}"
  ensure (suffixes.contains "") "Missing main retained artifact"
  let dependencies ← asIO ((key.getObjValD "dependencies").getObj?)
  for (name, expected) in dependencies.toList do
    let depPrefix := "project/.lake/build/lib/lean/"
    if name.startsWith depPrefix && name.endsWith ".olean" then
      let name := (name.drop depPrefix.length).toString
      let some actual := files[name]?
        | throw (IO.userError s!"Missing retained dependency: {name}")
      ensure (sameIdentity actual expected) s!"Retained dependency identity mismatch: {name}"

private partial def verifyExternalDirectory (directory : FilePath)
    (known : Std.HashSet String) : IO Unit := do
  for entry in ← directory.readDir do
    let info ← entry.path.symlinkMetadata
    if info.type == .dir then
      verifyExternalDirectory entry.path known
    else if entry.fileName.endsWith ".olean" || entry.fileName.endsWith ".olean.private" ||
        entry.fileName.endsWith ".olean.server" then
      ensure (known.contains entry.path.toString) s!"Missing retained external dependency: {entry.path}"

/-- Reuse immutable compiled roots and recheck the current concrete theorem. -/
def full (options : Options) (pin : Json) (manifestPath : FilePath) : IO Unit := do
  ensure (options.size == 4 && options.native && options.proofPhase.isNone)
    "Retained proof mode currently supports only the complete native 4x4 audit"
  IO.FS.createDirAll options.work
  IO.FS.withFile (options.work / "audit.lock") .append fun lock => do
    ensure (← lock.tryLock) "Another audit uses this workspace"
    let reportPath := options.work / "audit-report.json"
    if ← reportPath.pathExists then IO.FS.removeFile reportPath
    let ctx ← context options pin
    let ctx := {ctx with code := Json.mkObj [("base", ctx.code),
      ("retained_controller", ← identity (options.repo / "Tools/Audit/Retained.lean"))]}
    let manifestPath ← IO.FS.realPath manifestPath
    let original ← identity manifestPath
    let saved ← jsonFile manifestPath
    ensure (saved.getObjValD "version" == toJson (1 : Nat) &&
      saved.getObjValD "theorem" == toJson options.theoremName) "Retained manifest version/theorem mismatch"
    let toolchain ← field saved "lean_toolchain"
    let commit ← field saved "lean_commit"
    let mathlib ← field saved "mathlib_revision"
    ensure (toolchain == "leanprover/lean4:v4.37.0-rc1" &&
      commit == "0b77e12952ad39077d80d8bd6b66d601f225c321" &&
      mathlib == "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52" &&
      pin.getObjValD "lean_toolchain" == toJson toolchain &&
      pin.getObjValD "mathlib_revision" == toJson mathlib) "Retained toolchain/Mathlib pin mismatch"
    let version ← stage ctx "retained-lean-version" "lean" #["--version"] options.repo
    ensure (version.startsWith "Lean (version 4.37.0-rc1," && (version.splitOn commit).length == 2)
      "Actual retained Lean compiler version mismatch"
    let revision ← stage ctx "retained-mathlib-revision" "git"
      #["-C", (options.repo / ".lake/packages/mathlib").toString, "rev-parse", "HEAD"] options.repo
    ensure (revision.trimAscii.copy == mathlib) "Actual retained Mathlib revision mismatch"
    let library := FilePath.mk (← field saved "library")
    ensure library.isAbsolute "Retained library must be absolute"
    let searchPath ← field saved "search_path"
    ensure ((searchPath.splitOn ":").head? == some library.toString) "Retained library must lead Lean search path"
    let files ← records saved "files"
    ensure (!files.isEmpty) "Empty retained proof closure"
    let mut modules : Array String := #[]
    let mut checks := ""
    let mut libraryPaths : Std.HashSet String := {}
    let mut fileIndex : Std.HashMap String Json := {}
    for index in [:files.size] do
      let item := files[index]!
      if index % 32 == 0 then
        IO.println s!"AUDIT_RETAINED_FILES {index}/{files.size}"
        (← IO.getStdout).flush
      ensure (options.withinTimeLimit ((← IO.monoMsNow) - ctx.startedMs)) "Retained audit time limit exceeded"
      let name ← field item "module"
      ensure (moduleValid name && !modules.contains name) "Invalid or repeated retained module"
      modules := modules.push name
      fileIndex := fileIndex.insert name item
      libraryPaths := libraryPaths.insert (library / name).toString
      -- Hash the exact path Lean will import. This also accepts an identical
      -- local copy and avoids separately hashing or copying the origin blob.
      let loaded := Json.mkObj [("path", toJson (library / name).toString),
        ("sha256", item.getObjValD "sha256"), ("bytes", item.getObjValD "bytes")]
      checks := checks ++ (← checkRecord loaded)
    verifyExternalDirectory library libraryPaths
    for name in #["GoFormal/AuditRoot.olean", "GoFormal/AuditWhiteRoot.olean"] do
      ensure (modules.contains name) s!"Missing retained root: {name}"
    let receipts ← records saved "receipts"
    ensure (!receipts.isEmpty) "Missing retained proof receipts"
    for index in [:receipts.size] do
      let item := receipts[index]!
      if index % 32 == 0 then
        IO.println s!"AUDIT_RETAINED_RECEIPTS {index}/{receipts.size}"
        (← IO.getStdout).flush
      ensure (options.withinTimeLimit ((← IO.monoMsNow) - ctx.startedMs)) "Retained audit time limit exceeded"
      checks := checks ++ (← checkRecord item)
      checkReceipt (← jsonFile (FilePath.mk (← field item "path"))) fileIndex
    let core := saved.getObjValD "core_manifest"
    ensure (core.getObjValD "sha256" == toJson "159c1b4db683443e68eed63a7d9d4f720103c78fd289a9a322a569d12dceebb9")
      "Retained core manifest pin mismatch"
    checks := checks ++ (← checkRecord core)
    for line in (← IO.FS.readFile (FilePath.mk (← field core "path"))).splitOn "\n" do
      if !line.isEmpty then
        let parts := line.splitOn "  "
        ensure (parts.length == 2) "Malformed retained core manifest"
        let some item := fileIndex[parts[1]!]?
          | throw (IO.userError s!"Missing retained core dependency: {parts[1]!}")
        ensure (item.getObjValD "sha256" == toJson parts[0]!) "Retained core dependency mismatch"
    let external ← records saved "external_files"
    ensure (!external.isEmpty) "Missing retained external dependency closure"
    let mut externalPaths : Std.HashSet String := {}
    for item in external do
      let path ← field item "path"
      ensure (!externalPaths.contains path) "Repeated retained external dependency"
      externalPaths := externalPaths.insert path
      checks := checks ++ (← checkRecord item)
    for directory in (searchPath.splitOn ":").drop 1 do
      ensure ((FilePath.mk directory).isAbsolute) "Invalid retained external search path"
      verifyExternalDirectory (FilePath.mk directory) externalPaths
    let checksumFile := options.work / "retained-sha256.txt"
    IO.FS.writeFile checksumFile checks
    -- No outputs means stage always rehashes, even on a previous successful run.
    let _ ← stage ctx "retained-verify-all-blobs" "sha256sum"
      #["--quiet", "--strict", "-c", checksumFile.toString] options.repo #[] #[manifestPath, checksumFile]
    let project := options.work / "lean-project"
    let artifacts := project / ".lake/build/lib/lean/GoFormal"
    IO.FS.createDirAll artifacts
    -- Lean resolves a namespace from its first directory. Keep the complete
    -- imported closure beside the new final outputs; links copy no proof data.
    let _ ← stage ctx "retained-link-import-closure" "cp"
      #["-asf", "--", (library / ".").toString, (project / ".lake/build/lib/lean").toString]
      options.repo #[] #[manifestPath]
    IO.FS.createDirAll (project / "GoFormal")
    let source := options.repo / "GoFormal/FourByFourDraw.lean"
    let shared := options.repo / "GoFormal/SquareBoardDraw.lean"
    let final := artifacts / "FourByFourDraw.olean"
    let sharedArtifact := artifacts / "SquareBoardDraw.olean"
    for name in #["SquareBoardDraw", "FourByFourDraw"] do
      IO.FS.writeFile (project / "GoFormal" / (name ++ ".lean"))
        (← IO.FS.readFile (options.repo / "GoFormal" / (name ++ ".lean")))
    let args := #["LEAN_PATH=" ++ (project / ".lake/build/lib/lean").toString ++ ":" ++ searchPath,
      "lean", s!"-j{options.jobs}"]
    let _ ← stage ctx "retained-compile-current-square" "env"
      (args ++ #["-o", sharedArtifact.toString, "GoFormal/SquareBoardDraw.lean"])
      project #[sharedArtifact] #[manifestPath, shared, project / "GoFormal/SquareBoardDraw.lean", checksumFile]
    let log ← stage ctx "retained-compile-current-four" "env"
      (args ++ #["-o", final.toString, "GoFormal/FourByFourDraw.lean"])
      project #[final] #[manifestPath, source, project / "GoFormal/FourByFourDraw.lean", shared, sharedArtifact, checksumFile]
    let axioms ← finalAxioms log options.theoremName options.native
    ensure ((← identity manifestPath) == original) "Retained manifest changed during audit"
    atomicJson reportPath (Json.mkObj [
      ("status", toJson "passed"), ("theorem", toJson options.theoremName),
      ("full_proof_accepted", toJson true), ("unconditional", toJson true),
      ("reuse_mode", toJson "retained_compiled_proofs"), ("full_regenerated", toJson false),
      ("pin", pin), ("axioms", toJson axioms), ("retained_manifest", original),
      ("retained_manifest_path", toJson manifestPath.toString), ("verified_blobs", toJson (files.size + external.size)),
      ("verified_receipts", toJson receipts.size), ("final_source", ← identity source),
      ("shared_source", ← identity shared), ("final_artifact", ← identity final),
      ("proof_context", toJson project.toString)])
    finishProgress ctx.progress options true
    lock.flush
    IO.println s!"✅ FULL PROOF ACCEPTED: {options.theoremName}; reuse_mode=retained_compiled_proofs; full_regenerated=false; report={reportPath}"

end GoFormal.Audit.Retained
