import Tools.Audit.Manifest
import Tools.Audit.ExpandUnits

/-! Checkpoints contain candidate data, not mathematical proofs. The resumed
prefix must pass the independent entry checker before it can be reused. Only
new records are written; data/index files commit before the prefix manifest. -/
namespace GoFormal.Audit.ExpansionCheckpoint
open Lean System GameSpec

structure Store where
  directory : FilePath
  context : String
  manifest : IO.Ref Units.Manifest
  maxBytes : Nat := 8388608
  maxRecords : Nat := 500

def create (directory : FilePath) (context : String) : IO Store := do
  let manifest ← IO.mkRef (← Units.makeManifest context #[])
  return {directory, context, manifest}

def commit {State Action Cut : Type} (store : Store)
    (buffer : ExpandUnits.Buffer State Action Cut)
    (encode : Nat → Nat → UnitDagChecker.Entry State Action Cut → Json) : IO Unit := do
  ensure (buffer.origins.size == buffer.entries.size) "Checkpoint origin count mismatch"
  let saved ← store.manifest.get
  ensure (saved.context == store.context && saved.count ≤ buffer.entries.size)
    "Checkpoint prefix changed"
  if saved.count == buffer.entries.size then return
  let mut manifest := saved
  let mut start := saved.count
  while start < buffer.entries.size do
    let mut records := #[]
    let mut bytes := 8
    while start + records.size < buffer.entries.size && records.size < store.maxRecords do
      let i := start + records.size
      let some entry := buffer.entries[i]? | throw (IO.userError "Missing checkpoint entry")
      let some origin := buffer.origins[i]? | throw (IO.userError "Missing checkpoint origin")
      let payload := (encode i origin entry).compress.toUTF8
      ensure (payload.size + 16 ≤ store.maxBytes) "One checkpoint entry exceeds byte bound"
      if bytes + 8 + payload.size > store.maxBytes then break
      records := records.push ({kind := "node", payload} : Units.Record)
      bytes := bytes + 8 + payload.size
    ensure (!records.isEmpty) "Empty checkpoint pack"
    let (pack, data) ← Units.encode store.context records store.maxBytes
    let _ ← Units.save store.directory pack data store.maxBytes
    let reference : Units.PackReference := {
      id := Units.packId pack, first := start,
      count := records.size, leaves := 0, nodes := records.size, bytes := pack.bytes}
    start := start + records.size
    manifest := {manifest with
      packs := manifest.packs.push reference,
      count := start, nodes := start}
    -- The old prefix was validated on restoration. The appended interval is
    -- constructed from a newly validated pack; avoid rescanning all old packs.
    atomicJson (store.directory / "manifest.json") (toJson manifest)
    store.manifest.set manifest
    IO.println s!"AUDIT_EXPANSION_CHECKPOINT {start} candidate units saved; total unknown"
    (← IO.getStdout).flush

def restore {State Action Cut : Type} (store : Store)
    (decode : Nat → Json → IO (Nat × UnitDagChecker.Entry State Action Cut))
    (stateKey : State → String)
    (check : Array (UnitDagChecker.Entry State Action Cut) → Nat → Bool) :
    IO (ExpandUnits.Buffer State Action Cut) := do
  let index := store.directory / "manifest.json"
  if !(← index.pathExists) then return {}
  try
    let manifest : Units.Manifest ← asIO (fromJson? (← jsonFile index))
    manifest.validate
    ensure (manifest.context == store.context && manifest.leaves == 0)
      "Checkpoint belongs to another semantic context"
    let mut buffer : ExpandUnits.Buffer State Action Cut := {}
    for reference in manifest.packs do
      let (pack, bytes) ← Units.load (store.directory / (reference.id ++ ".json")) store.maxBytes
      ensure (Units.packId pack == reference.id && pack.context == store.context &&
        pack.records.size == reference.count && pack.bytes == reference.bytes &&
        reference.nodes == reference.count) "Checkpoint pack does not match the prefix manifest"
      for location in pack.records do
        let ordinal := buffer.entries.size
        ensure (location.kind == "node") "Checkpoint contains a non-node record"
        let some text := String.fromUTF8? (bytes.extract location.offset (location.offset + location.bytes))
          | throw (IO.userError "Checkpoint payload is not UTF-8")
        let (origin, entry) ← decode ordinal (← asIO (Json.parse text))
        let entries := buffer.entries.push entry
        ensure (check entries ordinal) "Restored candidate failed independent entry check"
        buffer := {buffer with
          entries, origins := buffer.origins.push origin,
          cache := buffer.cache.insert (toString origin ++ ":" ++ stateKey entry.state) ordinal}
    ensure (buffer.entries.size == manifest.count) "Incomplete checkpoint inventory"
    store.manifest.set manifest
    IO.println s!"AUDIT_EXPANSION_RESUMED {manifest.count} independently rechecked candidate units"
    (← IO.getStdout).flush
    return buffer
  catch error =>
    IO.println s!"AUDIT_EXPANSION_CHECKPOINT_REJECTED rebuilding candidate data: {error}"
    (← IO.getStdout).flush
    return {}

end GoFormal.Audit.ExpansionCheckpoint
