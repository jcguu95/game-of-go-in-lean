import Tools.Audit.Config
import Std.Data.HashMap
import Std.Data.HashSet

/-! Bounded packed work units and deterministic assignments. These are untrusted
storage records, not proof certificates. Only checked Lean declarations can
justify acceptance. One pack contains many units; no per-node file is created. -/
namespace GoFormal.Audit.Units
open Lean System

structure Record where
  kind : String
  payload : ByteArray

structure Location where
  id : String
  kind : String
  offset : Nat
  bytes : Nat
  deriving ToJson, FromJson, BEq, Repr, Inhabited

structure Pack where
  version : Nat := 1
  context : String
  dataSha256 : String
  bytes : Nat
  records : Array Location
  deriving ToJson, FromJson

structure Assignment where
  manifest : String
  partition : Nat := 0
  partitions : Nat := 1
  unitIds : Array String := #[]
  deriving ToJson, FromJson

structure IndexedLocation where
  pack : String
  location : Location
  deriving ToJson, FromJson, Inhabited

def packId (pack : Pack) : String :=
  Hash.digest ((pack.context ++ "\n" ++ pack.dataSha256).toUTF8)

private def validDigest (value : String) : Bool :=
  value.length == 64 && value.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

private def kindOK (value : String) : Bool := value == "leaf" || value == "node"

/-- Semantic context must bind rules, checker version and input identity. Worker
count, machine name and resource limits do not belong in this identity. -/
def recordId (context kind : String) (payload : ByteArray) : String :=
  kind ++ ":" ++ Hash.digest ((context ++ "\n" ++ kind ++ "\n").toUTF8 ++ payload)

private def magic : ByteArray := "GOAUDIT1".toUTF8

private def lengthBytes (length : Nat) : ByteArray := Id.run do
  let mut result := ByteArray.empty
  for i in [0:8] do result := result.push (UInt8.ofNat (length / 256 ^ i))
  return result

private def decodeLength (bytes : ByteArray) (offset : Nat) : Nat := Id.run do
  let mut result := 0
  for i in [0:8] do result := result + bytes[offset + i]!.toNat * 256 ^ i
  return result

/-- Packs at most the caller's chosen bound. The index records exact positions
and digests; the payload remains opaque to this storage layer. -/
def encode (context : String) (records : Array Record) (maxBytes : Nat) : IO (Pack × ByteArray) := do
  ensure (validDigest context) "Invalid semantic context digest"
  ensure (magic.size ≤ maxBytes) "Pack bound cannot hold its header"
  let mut bytes := magic
  let mut locations := #[]
  let mut seen : Std.HashSet String := {}
  for record in records do
    ensure (kindOK record.kind) "Unknown work unit kind"
    let id := recordId context record.kind record.payload
    ensure (!seen.contains id) "Duplicate unit inside pack"
    seen := seen.insert id
    ensure (bytes.size + 8 + record.payload.size ≤ maxBytes) "Pack exceeds configured bound"
    bytes := bytes ++ lengthBytes record.payload.size
    locations := locations.push {id, kind := record.kind, offset := bytes.size, bytes := record.payload.size}
    bytes := bytes ++ record.payload
  return ({context, dataSha256 := Hash.digest bytes, bytes := bytes.size, records := locations}, bytes)

/-- Validates all indexing and payload identities before any unit is scheduled. -/
def validate (pack : Pack) (data : ByteArray) (maxBytes : Nat) : IO Unit := do
  ensure (pack.version == 1 && validDigest pack.context && validDigest pack.dataSha256)
    "Unsupported or malformed pack index"
  ensure (data.size ≤ maxBytes && data.size == pack.bytes &&
    data.extract 0 magic.size == magic && Hash.digest data == pack.dataSha256)
    "Pack is missing, damaged or exceeds its bound"
  let mut position := magic.size
  let mut seen : Std.HashSet String := {}
  for location in pack.records do
    ensure (kindOK location.kind && position + 8 ≤ data.size &&
      location.offset == position + 8) "Invalid unit index"
    let length := decodeLength data position
    ensure (length == location.bytes && location.offset + length ≤ data.size)
      "Truncated or inconsistent unit record"
    let payload := data.extract location.offset (location.offset + length)
    ensure (location.id == recordId pack.context location.kind payload && !seen.contains location.id)
      "Wrong or duplicate unit identity"
    seen := seen.insert location.id
    position := location.offset + length
  ensure (position == data.size) "Unindexed trailing data"

/-- The immutable data file is committed first; the index is the commit marker.
A crash before the index rename leaves an unused pack, never accepted work. -/
def save (directory : FilePath) (pack : Pack) (data : ByteArray) (maxBytes : Nat) : IO FilePath := do
  validate pack data maxBytes
  IO.FS.createDirAll directory
  let name := packId pack
  let target := directory / (name ++ ".bin")
  let temporary := directory / (name ++ s!".tmp.{← IO.monoNanosNow}")
  IO.FS.writeBinFile temporary data
  IO.FS.rename temporary target
  let index := directory / (name ++ ".json")
  atomicJson index (toJson pack)
  return index

/-- Local and fetched packs use the same validator. A fetch implementation must
return the indexed bytes; network success alone is never acceptance. -/
def load (index : FilePath) (maxBytes : Nat) : IO (Pack × ByteArray) := do
  ensure ((← index.metadata).byteSize.toNat ≤ maxBytes) "Pack index exceeds memory bound"
  let pack : Pack ← asIO (fromJson? (← jsonFile index))
  let dataFile := index.parent.getD "." / (packId pack ++ ".bin")
  ensure ((← dataFile.metadata).byteSize.toNat ≤ maxBytes) "Pack exceeds memory bound"
  let data ← IO.FS.readBinFile dataFile
  validate pack data maxBytes
  return (pack, data)

/-- Assign against the stable global manifest order, not local discovery order.
Partitions are disjoint and cover the manifest. Explicit IDs restrict selection. -/
def select (manifest : String) (ids : Array String) (assignment : Assignment) : IO (Array String) := do
  ensure (validDigest manifest && assignment.manifest == manifest) "Assignment targets another manifest"
  ensure (assignment.partitions > 0 && assignment.partition < assignment.partitions) "Invalid partition"
  let mut seen : Std.HashSet String := {}
  for id in ids do
    ensure (!seen.contains id) "Duplicate ID in global manifest"
    seen := seen.insert id
  for id in assignment.unitIds do ensure (seen.contains id) "Assignment contains an unknown unit"
  let explicit : Std.HashSet String := assignment.unitIds.foldl (fun set id => set.insert id) {}
  let mut selected := #[]
  for i in [0:ids.size] do
    if i % assignment.partitions == assignment.partition &&
        (assignment.unitIds.isEmpty || explicit.contains ids[i]!) then
      selected := selected.push ids[i]!
  return selected

/-- Merging independent indexes deduplicates only identical content identities.
An equal board with another history has another payload and therefore another ID. -/
def merge (context : String) (packs : Array Pack) : IO (Array IndexedLocation) := do
  let mut records := #[]
  let mut seen : Std.HashMap String Location := {}
  for pack in packs do
    ensure (pack.context == context && pack.version == 1) "Cannot merge different semantic contexts"
    for location in pack.records do
      if let some earlier := seen[location.id]? then
        ensure (earlier.kind == location.kind && earlier.bytes == location.bytes)
          "Conflicting unit identity"
      else
        seen := seen.insert location.id location
        records := records.push {pack := packId pack, location}
  return records

end GoFormal.Audit.Units
