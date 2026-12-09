import Tools.Audit.Units

/-! A bounded global work index: one entry per immutable pack, rather than one
entry per node. Assignments use global ordinals across all packs. -/
namespace GoFormal.Audit.Units
open Lean

structure PackReference where
  id : String
  first : Nat
  count : Nat
  leaves : Nat
  nodes : Nat
  bytes : Nat
  deriving ToJson, FromJson, Inhabited

structure Manifest where
  version : Nat := 1
  context : String
  packs : Array PackReference
  count : Nat
  leaves : Nat
  nodes : Nat
  deriving ToJson, FromJson

/-- Small canonical manifest identity. Actual units retain their own content IDs. -/
def Manifest.identity (manifest : Manifest) : String :=
  Hash.digest ((toJson manifest).compress.toUTF8)

/-- Creation requires validated pack indexes. Payload validation is performed
when loading each pack; this manifest does not certify its mathematical content. -/
def makeManifest (context : String) (packs : Array Pack) : IO Manifest := do
  let mut refs := #[]
  let mut first := 0
  let mut leaves := 0
  let mut nodes := 0
  let mut seen : Std.HashSet String := {}
  for pack in packs do
    ensure (pack.context == context && pack.version == 1) "Manifest has mixed semantic contexts"
    let id := packId pack
    ensure (!seen.contains id) "Manifest contains a repeated pack"
    seen := seen.insert id
    let leafCount := (pack.records.filter (fun location => location.kind == "leaf")).size
    let nodeCount := (pack.records.filter (fun location => location.kind == "node")).size
    ensure (leafCount + nodeCount == pack.records.size) "Manifest contains an unknown unit kind"
    refs := refs.push {id, first, count := pack.records.size, leaves := leafCount, nodes := nodeCount, bytes := pack.bytes}
    first := first + pack.records.size
    leaves := leaves + leafCount
    nodes := nodes + nodeCount
  return {context, packs := refs, count := first, leaves, nodes}

/-- Checks interval coverage without loading all unit IDs or payloads. -/
def Manifest.validate (manifest : Manifest) : IO Unit := do
  ensure (manifest.version == 1) "Unsupported manifest version"
  ensure (manifest.context.length == 64) "Malformed manifest context"
  let mut first := 0
  let mut leaves := 0
  let mut nodes := 0
  let mut seen : Std.HashSet String := {}
  for reference in manifest.packs do
    ensure (reference.first == first && reference.leaves + reference.nodes == reference.count &&
      !seen.contains reference.id) "Manifest intervals overlap, leave a gap or duplicate a pack"
    seen := seen.insert reference.id
    first := first + reference.count
    leaves := leaves + reference.leaves
    nodes := nodes + reference.nodes
  ensure (first == manifest.count && leaves == manifest.leaves && nodes == manifest.nodes)
    "Manifest total does not match its intervals"

/-- Stream a real audit inventory into bounded packs. Completed packs are saved
immediately; only a complete inventory commits its final manifest. This is
transport metadata and never a proof of the stored obligations. -/
def saveRecords (directory : System.FilePath) (context : String) (count : Nat)
    (render : Nat → IO Record) (maxBytes := 8388608) (maxRecords := 500) : IO Manifest := do
  ensure (maxBytes ≥ 16 && maxRecords > 0) "Invalid pack resource bounds"
  let mut packs := #[]
  let mut records := #[]
  let mut bytes := 8
  for i in [:count] do
    let record ← render i
    ensure (record.payload.size + 16 ≤ maxBytes) "One obligation exceeds the pack byte bound"
    if records.size ≥ maxRecords || bytes + 8 + record.payload.size > maxBytes then
      let (pack, payload) ← encode context records maxBytes
      let _ ← save directory pack payload maxBytes
      packs := packs.push pack
      records := #[]
      bytes := 8
    records := records.push record
    bytes := bytes + 8 + record.payload.size
  unless records.isEmpty do
    let (pack, payload) ← encode context records maxBytes
    let _ ← save directory pack payload maxBytes
    packs := packs.push pack
  let manifest ← makeManifest context packs
  manifest.validate
  IO.FS.createDirAll directory
  atomicJson (directory / "manifest.json") (toJson manifest)
  return manifest

/-- Call per pack. Explicit IDs absent from this pack may occur in another pack;
the scheduler checks that all requested IDs were encountered by the end of the
manifest scan. Only the current bounded pack is retained in memory. -/
def selectPack (manifest : Manifest) (reference : PackReference) (pack : Pack)
    (assignment : Assignment) : IO (Array Location) := do
  manifest.validate
  ensure (assignment.manifest == manifest.identity && assignment.partitions > 0 &&
    assignment.partition < assignment.partitions) "Wrong manifest or partition"
  ensure (manifest.packs.any (fun entry => entry.id == reference.id &&
    entry.first == reference.first && entry.count == reference.count)) "Pack is outside the manifest"
  ensure (reference.id == packId pack && pack.context == manifest.context &&
    reference.count == pack.records.size && reference.bytes == pack.bytes &&
    reference.leaves == (pack.records.filter (fun location => location.kind == "leaf")).size &&
    reference.nodes == (pack.records.filter (fun location => location.kind == "node")).size)
    "Pack identity or progress counts mismatch"
  let explicit : Std.HashSet String := assignment.unitIds.foldl (fun set id => set.insert id) {}
  let mut selected := #[]
  for i in [0:pack.records.size] do
    if (reference.first + i) % assignment.partitions == assignment.partition &&
        (assignment.unitIds.isEmpty || explicit.contains pack.records[i]!.id) then
      selected := selected.push pack.records[i]!
  return selected

end GoFormal.Audit.Units
