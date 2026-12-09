import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson

/-! Structural import of untrusted Rust data. Only compilation of the emitted
checker equality and application of root_sound prove the game result. -/
namespace GoFormal.Audit.Emit
open Lean System

private def expect {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error message => throw (IO.userError message)

private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Flush progress even when Lean's stdout is a pipe rather than a terminal. -/
private def progress (handle : IO.FS.Handle) (message : String) : IO Unit :=
  handle.putStrLn s!"#eval do\n  IO.println {toJson message |>.compress}\n  (← IO.getStdout).flush"

private def fields (value : Json) (names : List String) : IO Unit := do
  let object ← expect value.getObj?
  let actual := object.toList.map Prod.fst
  ensure (actual.length == names.length && names.all actual.contains) "Unexpected JSON fields"

private def get (value : Json) (name : String) : IO Json := expect (value.getObjVal? name)
private def text (value : Json) (name : String) : IO String := do expect (← get value name).getStr?
private def natural (value : Json) (name : String) : IO Nat := do expect (← get value name).getNat?
private def items (value : Json) (name : String) : IO (Array Json) := do expect (← get value name).getArr?

private def point (size code : Nat) : IO String := do
  ensure (code < size * size) "Point outside the board"
  return s!"({code / size}, {code % size})"

private def mask (size bits : Nat) : IO String := do
  ensure (bits < 2 ^ (size * size)) "Mask outside the board"
  let mut members := #[]
  for i in [0:size * size] do
    if bits / 2 ^ i % 2 == 1 then members := members.push (← point size i)
  return if members.isEmpty then "∅" else "{" ++ String.intercalate ", " members.toList ++ "}"

private def children (node : Json) (parent : Nat) : IO String := do
  let mut values := #[]
  for reference in ← items node "children" do
    let index ← expect reference.getNat?
    ensure (index < parent) "Dependency must refer to an earlier node"
    values := values.push (toString index)
  return "[" ++ String.intercalate ", " values.toList ++ "]"

private partial def merge (names : Array String) : String :=
  if names.size == 0 then "#[]"
  else if names.size == 1 then names[0]!
  else
    let middle := names.size / 2
    "(" ++ merge (names.extract 0 middle) ++ " ++ " ++ merge (names.extract middle names.size) ++ ")"

def array (handle : IO.FS.Handle) (name element : String) (size : Nat)
    (render : Nat → IO String) (privateDecl := true) : IO Unit := do
  let visibility := if privateDecl then "private " else ""
  if size ≤ 512 then
    handle.putStrLn s!"{visibility}def {name} : Array {element} :="
    handle.putStr "  #["
    for i in [0:size] do
      if i > 0 then handle.putStr ",\n    "
      handle.putStr (← render i)
    handle.putStrLn "]\n"
  else
    let mut names := #[]
    for chunk in [0:(size + 511) / 512] do
      let part := s!"{name}_chunk_{chunk}"
      names := names.push part
      handle.putStrLn s!"private def {part} : Array {element} :="
      handle.putStr "  #["
      for i in [chunk * 512:min size ((chunk + 1) * 512)] do
        if i > chunk * 512 then handle.putStr ",\n    "
        handle.putStr (← render i)
      handle.putStrLn "]\n"
    handle.putStrLn s!"{visibility}def {name} : Array {element} :=\n  {merge names}\n"

private def localNode (size : Nat) (nodes : Array Json) (index : Nat) : IO String := do
  let node := nodes[index]!
  match ← text node "kind" with
  | "leaf" => fields node ["kind"]; return ".leaf"
  | "choose" =>
    fields node ["kind", "code", "children"]
    return s!".choose (.place {← point size (← natural node "code")}) {← children node index}"
  | "respond" =>
    fields node ["kind", "children"]
    return s!".respond {← children node index}"
  | _ => throw (IO.userError "Unsupported local node")

private def rootNode (size : Nat) (nodes : Array Json) (witnesses : Nat) (index : Nat) : IO String := do
  let node := nodes[index]!
  match ← text node "kind" with
  | "leaf" => fields node ["kind"]; return ".terminal"
  | "cut" =>
    fields node ["kind", "witness"]
    let witness ← natural node "witness"
    ensure (witness < witnesses) "Unknown static witness"
    return s!".cut cut_{witness}"
  | "respond" =>
    fields node ["kind", "children"]
    return s!".respond {← children node index}"
  | "respond_all" =>
    fields node ["kind", "children"]
    let slots ← items node "children"
    ensure (slots.size == size * size + 2) "Expected one slot per actual action"
    let mut values := #[]
    for slot in slots do
      values := values.push (← children (Json.mkObj [("children", slot)]) index)
    return ".respondAll [" ++ String.intercalate ", " values.toList ++ "]"
  | "choose" =>
    fields node ["kind", "action", "children"]
    let action ← get node "action"
    let move ← match action with
      | .str "pass" => pure ".pass"
      | .str "resign" => pure ".resign"
      | .obj _ => do
        fields action ["row", "col"]
        let row ← natural action "row"
        let col ← natural action "col"
        ensure (row < size && col < size) "Action outside the board"
        pure s!"(.place ({row}, {col}))"
      | _ => throw (IO.userError "Invalid action")
    return s!".choose {move} {← children node index}"
  | _ => throw (IO.userError "Unknown root node; unfinished leaves are forbidden")

private def leaf (size : Nat) (handle : IO.FS.Handle) (witness : Json) (localCount index : Nat)
    (decision : String) (privateCut := true) : IO Unit := do
  fields witness ["kind", "cores", "rooms", "regions"]
  let mut cores := #[]
  for core in ← items witness "cores" do
    fields core ["seed", "stones"]
    cores := cores.push s!"⟨{← point size (← natural core "seed")}, {← mask size (← natural core "stones")}⟩"
  let mut rooms := #[]
  for room in ← items witness "rooms" do rooms := rooms.push (← mask size (← expect room.getNat?))
  handle.putStrLn s!"private def pure_{index} : PureEyeLeaf.Witness {size} {size} :="
  handle.putStrLn ("  ⟨[" ++ String.intercalate ", " cores.toList ++ "], [" ++
                    String.intercalate ", " rooms.toList ++ "]⟩")
  let mut regions := #[]
  for region in ← items witness "regions" do
    fields region ["region", "anchors", "white", "interior", "root"]
    let interior ← expect (← get region "interior").getBool?
    let root ← natural region "root"
    ensure (root < localCount) "Invalid local root"
    regions := regions.push s!"⟨⟨{← mask size (← natural region "region")}, {← mask size (← natural region "anchors")}, {interior}⟩, ⟨{← mask size (← natural region "white")}, ∅, .white, false⟩, localPrograms, {root}⟩"
  handle.putStrLn s!"private theorem pure_valid_{index} : pure_{index}.Valid :="
  handle.putStrLn s!"  (pure_{index}.validate_correct).mp (by {decision})"
  let visibility := if privateCut then "private " else ""
  match ← text witness "kind" with
  | "pure" =>
    ensure regions.isEmpty "Pure witness contains regions"
    handle.putStrLn s!"{visibility}def cut_{index} : Cut {size} {size} :="
    handle.putStrLn s!"  .preparedPure pure_{index} pure_valid_{index}\n"
  | "regions" =>
    ensure (!regions.isEmpty) "Missing witness regions"
    handle.putStrLn s!"private def region_witness_{index} : RegionLeaf.Witness {size} {size} :="
    handle.putStrLn (s!"  ⟨pure_{index}, #[" ++ String.intercalate ",\n    " regions.toList ++ "]⟩")
    handle.putStrLn s!"private theorem local_checked_{index} : region_witness_{index}.localChecks = true := by {decision}"
    handle.putStrLn s!"{visibility}def cut_{index} : Cut {size} {size} :="
    handle.putStrLn s!"  .preparedRegions region_witness_{index} pure_valid_{index} local_checked_{index}\n"
  | _ => throw (IO.userError "Static witness kind disagrees with region list")

/-- Shared immutable local programs. This module performs no leaf or root
acceptance; independent leaf modules import its data. -/
def poolFile (data : Json) (output : FilePath) (size : Nat) : IO Unit := do
  let nodes ← items data "local_nodes"
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn "import GoFormal.SankoRootCertificate\nnamespace GoFormal.ImportedRoots\nopen LocalRegion SankoRootCertificate\nset_option maxHeartbeats 0"
    array handle "localPrograms" s!"(GameSpec.DagNode (Action {size} {size}))"
      nodes.size (localNode size nodes) false
    handle.putStrLn "end GoFormal.ImportedRoots"

/-- One bounded group of leaf proofs, reusable independently of later groups.
No root checker is run here. Imported cut definitions contain the proved local
conditions needed by the subsequent full-state obligations. -/
def leafBatchFile (data : Json) (output : FilePath) (size start count : Nat)
    (native := true) : IO Unit := do
  let nodes ← items data "local_nodes"
  let witnesses ← items data "static_witnesses"
  ensure (start + count ≤ witnesses.size) "Leaf batch exceeds the witness inventory"
  let decision := if native then "native_decide" else "decide +kernel"
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn "import GoFormal.AuditLocalPrograms\nnamespace GoFormal.ImportedRoots\nopen LocalRegion SankoRootCertificate\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\nset_option Elab.async false"
    progress handle s!"AUDIT_LEAF_BATCH_BEGIN {start} {count}"
    for index in [start:start + count] do
      leaf size handle witnesses[index]! nodes.size index decision false
    progress handle s!"AUDIT_LEAF_BATCH_END {start} {count}"
    handle.putStrLn "end GoFormal.ImportedRoots"

/-- Raw strategy data imports the already checked leaf groups. Its declarations
are not a root acceptance theorem; exact-state expansion and range proofs must
still be compiled before final assembly. -/
def rootDataFile (data : Json) (output : FilePath) (size : Nat) (winner : String)
    (leafModules : Array String) : IO Unit := do
  let certificates ← items data "certificates"
  ensure (certificates.size == 1) "Expected one root certificate"
  let cert := certificates[0]!
  let nodes ← items cert "nodes"
  let root ← natural cert "root"
  let witnesses ← items data "static_witnesses"
  ensure (root < nodes.size && (winner == "black" || winner == "white")) "Invalid root target"
  ensure (winner != "white" || witnesses.isEmpty) "White cuts are unsupported"
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn "import GoFormal.SankoRootCertificate\nimport GoFormal.TerminalRootCertificate"
    for moduleName in leafModules do
      ensure (moduleName.toList.all (fun c => ('a' ≤ c && c ≤ 'z') ||
        ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '.' || c == '_'))
        "Invalid leaf import name"
      handle.putStrLn s!"import {moduleName}"
    handle.putStrLn s!"namespace GoFormal.ImportedRoots.{if winner == "white" then "White" else "Black"}\nopen LocalRegion SankoRootCertificate\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384"
    let nodeType := if winner == "white" then "TerminalRootCertificate.Node" else "Node"
    array handle "rawNodes" s!"({nodeType} {size} {size})" nodes.size
      (rootNode size nodes witnesses.size) false
    handle.putStrLn s!"def rawRoot : Nat := {root}\nend GoFormal.ImportedRoots.{if winner == "white" then "White" else "Black"}"

/-- Validate producer framing and its exact requested target. This does not
accept any strategy or leaf; the emitted obligations still need Lean proofs. -/
def validate (data : Json) (size : Nat) (threshold : Int) (winner : String) : IO Json := do
  fields data ["format", "rules", "status", "pending_static", "export_expansions",
    "prefix_codes", "error", "local_nodes", "static_witnesses", "certificates"]
  ensure ((← text data "format") == "sanko-root-2" &&
          (← text data "rules") == "sanko-positional-superko-zero-komi") "Unsupported format or rules"
  ensure ((← text data "status") == "complete_unverified" &&
          (← natural data "pending_static") == 0 &&
          (← items data "prefix_codes").isEmpty && (← get data "error").isNull) "Incomplete root data"
  let _ ← natural data "export_expansions"
  let certificates ← items data "certificates"
  ensure (certificates.size == 1) "Expected one root certificate"
  let cert := certificates[0]!
  fields cert ["name", "rows", "cols", "winner", "threshold2", "nodes", "root"]
  let name ← text cert "name"
  let identifier := name.toList
  ensure (!identifier.isEmpty && identifier.all (fun c =>
    ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_') &&
    ('a' ≤ identifier.head! && identifier.head! ≤ 'z')) "Invalid certificate identifier"
  ensure ((size == 1 || size == 2 || size == 3 || size == 4 || size == 5) && (winner == "black" || winner == "white") &&
          (← natural cert "rows") == size && (← natural cert "cols") == size &&
          (← text cert "winner") == winner &&
          (← expect (← get cert "threshold2").getInt?) == threshold) "Certificate target mismatch"
  let localNodes ← items data "local_nodes"
  let witnesses ← items data "static_witnesses"
  let nodes ← items cert "nodes"
  let root ← natural cert "root"
  ensure (winner != "white" || witnesses.isEmpty) "White strategy must contain terminal leaves only"
  ensure (!localNodes.isEmpty && !nodes.isEmpty && root < nodes.size) "Invalid local pool or root"
  let terminals := nodes.foldl (fun total node => if node.getObjValD "kind" == toJson "leaf" then total + 1 else total) 0
  let cuts := nodes.foldl (fun total node => if node.getObjValD "kind" == toJson "cut" then total + 1 else total) 0
  return Json.mkObj [("nodes", toJson nodes.size), ("leaves", toJson witnesses.size),
    ("terminal_nodes", toJson terminals), ("cut_nodes", toJson cuts),
    ("root", toJson root), ("local_nodes", toJson localNodes.size)]

/-- Writes closed data and proof obligations, never a trusted producer verdict. -/
def file (data : Json) (sourceSha : String) (output : FilePath) (native := true) (size := 5) (threshold : Int := 49) (winner := "black") : IO Json := do
  fields data ["format", "rules", "status", "pending_static", "export_expansions",
    "prefix_codes", "error", "local_nodes", "static_witnesses", "certificates"]
  ensure ((← text data "format") == "sanko-root-2" &&
          (← text data "rules") == "sanko-positional-superko-zero-komi") "Unsupported format or rules"
  ensure ((← text data "status") == "complete_unverified" &&
          (← natural data "pending_static") == 0 &&
          (← items data "prefix_codes").isEmpty && (← get data "error").isNull) "Incomplete root data"
  let _ ← natural data "export_expansions"
  let certificates ← items data "certificates"
  ensure (certificates.size == 1) "Expected one root certificate"
  let cert := certificates[0]!
  fields cert ["name", "rows", "cols", "winner", "threshold2", "nodes", "root"]
  let name ← text cert "name"
  let identifier := name.toList
  ensure (!identifier.isEmpty && identifier.all (fun c =>
    ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_') &&
    ('a' ≤ identifier.head! && identifier.head! ≤ 'z')) "Invalid certificate identifier"
  ensure ((size == 1 || size == 2 || size == 3 || size == 4 || size == 5) && (winner == "black" || winner == "white") &&
          (← natural cert "rows") == size && (← natural cert "cols") == size &&
          (← text cert "winner") == winner &&
          (← expect (← get cert "threshold2").getInt?) == threshold) "Certificate target mismatch"
  let localNodes ← items data "local_nodes"
  let witnesses ← items data "static_witnesses"
  let nodes ← items cert "nodes"
  let root ← natural cert "root"
  ensure (winner != "white" || witnesses.isEmpty) "White strategy must contain terminal leaves only"
  ensure (!localNodes.isEmpty && !nodes.isEmpty && root < nodes.size) "Invalid local pool or root"
  IO.println ("AUDIT_GENERATED_COUNTS " ++ (Json.mkObj [
    ("nodes", toJson nodes.size), ("leaves", toJson witnesses.size)]).compress)
  (← IO.getStdout).flush
  let decision := if native then "native_decide" else "decide +kernel"
  IO.FS.withFile output .write fun handle => do
    handle.putStrLn s!"-- Untrusted source SHA256: {sourceSha}"
    handle.putStrLn "import GoFormal.SankoRootCertificate\nimport GoFormal.TerminalRootCertificate\nimport GoFormal.GameValue\n\nnamespace GoFormal.ImportedRoots\nopen LocalRegion SankoRootCertificate"
    handle.putStrLn "set_option maxRecDepth 16384\nset_option maxHeartbeats 0\nset_option Elab.async false\n"
    if winner == "black" then
      handle.putStrLn s!"def boardSize : Nat := {size}"
      handle.putStrLn s!"def boardPoints : Int := {(threshold + 1) / 2}\n"
    array handle "localPrograms" s!"(GameSpec.DagNode (Action {size} {size}))" localNodes.size (localNode size localNodes)
    progress handle s!"AUDIT_LEAVES_BEGIN {witnesses.size}"
    for index in [0:witnesses.size] do
      if index > 0 && index % 256 == 0 then
        progress handle s!"AUDIT_LEAF_POSITION {index}/{witnesses.size}"
      leaf size handle witnesses[index]! localNodes.size index decision
    progress handle s!"AUDIT_LEAVES_END {witnesses.size}"
    let stem := if winner == "white" then "audit_white_root" else "audit_root"
    let nodeType := if winner == "white" then "TerminalRootCertificate.Node" else "Node"
    let checker := if winner == "white" then "TerminalRootCertificate.checkRoot .white" else "checkRoot"
    let sound := if winner == "white" then "TerminalRootCertificate.root_sound .white" else "root_sound"
    array handle (stem ++ "_nodes") s!"({nodeType} {size} {size})" nodes.size (rootNode size nodes witnesses.size) false
    progress handle "AUDIT_ROOT_CHECK_BEGIN"
    handle.putStrLn s!"theorem {stem}_checked : {checker} ({threshold}) {stem}_nodes {root} = true := by {decision}"
    progress handle "AUDIT_ROOT_CHECK_END"
    handle.putStrLn s!"theorem {stem}_strategy : Nonempty ((Rules.sanko.playoutSpec rfl {size} {size}).Certificate"
    handle.putStrLn s!"    .{winner} (Outcome.ThresholdWin .{winner} ({threshold})) (State.initial : State {size} {size})"
    handle.putStrLn s!"    (State.initial : State {size} {size}).terminationRank) :="
    handle.putStrLn s!"  {sound} ({threshold}) {stem}_nodes {root} {stem}_checked"
    if winner == "white" then
      handle.putStrLn s!"theorem audit_white_bound : WhiteCanLimitTo Rules.sanko (State.initial : State {size} {size}) {(threshold - 1) / 2} :="
      handle.putStrLn s!"  WhiteCanLimitTo.of_certificate rfl {stem}_strategy"
    handle.putStrLn s!"#print axioms {stem}_strategy\nend GoFormal.ImportedRoots"
  return Json.mkObj [("nodes", toJson nodes.size), ("leaves", toJson witnesses.size)]

end GoFormal.Audit.Emit
