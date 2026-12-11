import Lake
open Lake DSL System

package «go-formal» where
  version := v!"0.1.0"
  -- The reusable theory uses legacy module headers with modular Mathlib.
  allowNonModules := true
  moreLeanArgs := #["-j4"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

@[default_target]
lean_lib GoFormal where
  roots := #[`GoFormal.GoSemantics, `GoFormal.GameResult, `GoFormal.FiveByFiveResult]
  -- Register the reusable dependency closure so fresh builds do not rely on
  -- pre-existing local .oleans. Generated concrete audit modules stay separate.
  globs := #[
    .one `GoFormal.AreaUpperStrategy,
    .one `GoFormal.Board,
    .one `GoFormal.BoardValidity,
    .one `GoFormal.BoardValues,
    .one `GoFormal.BoundedLocalRegion,
    .one `GoFormal.CaptureInvariant,
    .one `GoFormal.CaptureProperties,
    .one `GoFormal.CaptureSafety,
    .one `GoFormal.Certificate,
    .one `GoFormal.CertificateBudget,
    .one `GoFormal.CheckedChunks,
    .one `GoFormal.DagChecker,
    .one `GoFormal.Executable,
    .one `GoFormal.FastBoard,
    .one `GoFormal.FastSankoFrame,
    .one `GoFormal.FuegoMiaiConnection,
    .one `GoFormal.FuegoMiaiPersistence,
    .one `GoFormal.FuegoSafeExtension,
    .one `GoFormal.FiveByFive,
    .one `GoFormal.FiveByFiveResult,
    .one `GoFormal.FiveByFiveValue,
    .one `GoFormal.GameResult,
    .one `GoFormal.GameValue,
    .one `GoFormal.GoGameResult,
    .one `GoFormal.GoSemantics,
    .one `GoFormal.GuardedStrategyJoin,
    .one `GoFormal.HealthyRooms,
    .one `GoFormal.HistoryFilter,
    .one `GoFormal.HistoryFilterExceptions,
    .one `GoFormal.ImportedCertificates,
    .one `GoFormal.KomiStrategy,
    .one `GoFormal.KomiTransfer,
    .one `GoFormal.LocalRegion,
    .one `GoFormal.Play,
    .one `GoFormal.PlayoutBackend,
    .one `GoFormal.Properties,
    .one `GoFormal.PureEyeFamily,
    .one `GoFormal.PureEyeLeaf,
    .one `GoFormal.PureEyePreservation,
    .one `GoFormal.PureEyeScoring,
    .one `GoFormal.PureEyeStrategy,
    .one `GoFormal.RankedDagChecker,
    .one `GoFormal.RegionBlackBridge,
    .one `GoFormal.RegionComposition,
    .one `GoFormal.RegionCorrespondence,
    .one `GoFormal.RegionInterior,
    .one `GoFormal.RegionLeaf,
    .one `GoFormal.RegionOutside,
    .one `GoFormal.RegionPromotion,
    .one `GoFormal.RegionWhiteBridge,
    .one `GoFormal.RegionWorld,
    .one `GoFormal.RegionWorldMoves,
    .one `GoFormal.RoomReserve,
    .one `GoFormal.RootHistory,
    .one `GoFormal.RuleProfiles,
    .one `GoFormal.Rules,
    .one `GoFormal.SankoCheckedFrameRows,
    .one `GoFormal.SankoFrame,
    .one `GoFormal.SankoInitialRoot,
    .one `GoFormal.SankoOpening,
    .one `GoFormal.SankoRootCertificate,
    .one `GoFormal.SankoTransitions,
    .one `GoFormal.SankoValidFrame,
    .one `GoFormal.ScoreBounds,
    .one `GoFormal.Scoring,
    .one `GoFormal.Spec,
    .one `GoFormal.StateEquality,
    .one `GoFormal.StaticHistory,
    .one `GoFormal.StaticPassSafety,
    .one `GoFormal.StrategyBounds,
    .one `GoFormal.StrategyTransfer,
    .one `GoFormal.TerminalRootCertificate,
    .one `GoFormal.Termination,
    .one `GoFormal.UnitDagChecker,
    .one `GoFormal.UnitDagCheckerSmoke]

lean_lib AuditTools where
  roots := #[`Tools.Audit.Main]
  globs := #[.submodules `Tools.Audit]

lean_exe goAudit where
  root := `Tools.Audit.Main

/-- Explicitly audit the named theorem using the Lean controller. Ordinary
builds do not generate certificates. The complete audit has not been run. -/
script audit args do
  if args == ["--help"] then
    IO.println "lake run audit GoFormal/FiveByFiveDraw.lean GoFormal.FiveByFive.draw [--plan|--status] [--retained-proof MANIFEST] [--workers N --jobs N --batch-units N --proof-store PATH --proof-storage retain|temporary --memory-gib N --disk-gib N --hours N --work-dir PATH]"
    return 0
  let file :: theoremName :: _ := args | do
    IO.eprintln "Expected filename and theorem name. Use lake run audit --help."
    return 2
  unless (file == "GoFormal/OneByOneDraw.lean" && theoremName == "GoFormal.OneByOne.draw") ||
      (file == "GoFormal/FiveByFiveDraw.lean" && theoremName == "GoFormal.FiveByFive.draw") ||
      (file == "GoFormal/TwoByTwoDraw.lean" && theoremName == "GoFormal.TwoByTwo.draw") ||
      (file == "GoFormal/FourByFourDraw.lean" && theoremName == "GoFormal.FourByFour.draw") ||
      (file == "GoFormal/ThreeByThreeDraw.lean" && theoremName == "GoFormal.ThreeByThree.draw") do
    IO.eprintln "No certificate-generation recipe for that file/theorem."
    return 2
  let root := (← getRootPackage).dir
  IO.println "🛠️ Preparing the Lean audit executable; certificates will be generated and checked automatically."
  (← IO.getStdout).flush
  let executable ← runBuild goAudit.fetch
  let child ← IO.Process.spawn {
    cmd := executable.toString,
    args := args.toArray ++ #["--repo-dir", root.toString],
    cwd := some root, stdout := .inherit, stderr := .inherit }
  return ← child.wait
