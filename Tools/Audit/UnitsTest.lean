import Tools.Audit.Units
open Lean System GoFormal.Audit GoFormal.Audit.Units

private def rejects (action : IO Unit) : IO Unit := do
  let rejected ← try action; pure false catch _ => pure true
  ensure rejected "Expected rejection"

def main : IO Unit := do
  let context := Hash.digest "rules + checker + input".toUTF8
  let a : Record := {kind := "leaf", payload := "same board; history A".toUTF8}
  let b : Record := {kind := "node", payload := "same board; history B".toUTF8}
  let (first, bytes) ← encode context #[a, b] 4096
  validate first bytes 4096
  let (second, other) ← encode context #[b] 4096
  validate second other 4096
  let joined ← merge context #[first, second]
  ensure (joined.size == 2 && joined[0]!.pack == packId first) "Cross-machine merge lost units or pack locations"
  ensure (recordId context a.kind a.payload != recordId context b.kind b.payload)
    "Different obligations were merged"
  ensure (recordId context a.kind a.payload != recordId context a.kind b.payload)
    "Equal boards with different histories were merged"
  rejects (do let _ ← encode context #[a, a] 4096; pure ())
  rejects (do let _ ← encode context #[a] 8; pure ())
  rejects (do let _ ← encode context #[] 7; pure ())
  rejects (validate first (bytes.push 0) 4096)
  rejects (validate first (bytes.extract 0 (bytes.size - 1)) 4096)
  rejects (validate {first with records := first.records.reverse} bytes 4096)
  let (otherContext, _) ← encode (Hash.digest "other rules".toUTF8) #[a, b] 4096
  ensure (packId first != packId otherContext) "Contexts overwrite the same index"
  rejects (do let _ ← merge context #[first, otherContext]; pure ())
  let ids := joined.map (·.location.id)
  let manifest := Hash.digest ((toJson ids).compress.toUTF8)
  let p0 ← select manifest ids {manifest, partition := 0, partitions := 2}
  let p1 ← select manifest ids {manifest, partition := 1, partitions := 2}
  ensure (p0.size == 1 && p1.size == 1 && p0[0]! != p1[0]!) "Partitions overlap or omit work"
  let one ← select manifest ids {manifest, unitIds := #[ids[1]!]}
  ensure (one == #[ids[1]!]) "Single-unit assignment did not select exactly its unit"
  rejects (do let _ ← select manifest ids {manifest := context}; pure ())
  rejects (do let _ ← select manifest ids {manifest, partitions := 0}; pure ())
  rejects (do let _ ← select manifest ids {manifest, unitIds := #["unknown"]}; pure ())
  let work : FilePath := s!"/tmp/go-audit-units-{← IO.monoNanosNow}"
  let index ← save work first bytes 4096
  let (loaded, loadedBytes) ← load index 4096
  ensure (loaded.records == first.records && loadedBytes == bytes) "Packed round trip failed"
  IO.FS.writeBinFile (work / (packId first ++ ".bin")) (bytes.push 0)
  rejects (do let _ ← load index 4096; pure ())
  IO.println s!"AUDIT_UNITS_TESTS_PASSED; retained corruption fixture={work}"
