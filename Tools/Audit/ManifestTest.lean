import Tools.Audit.Manifest
open Lean GoFormal.Audit GoFormal.Audit.Units

private def rejects (action : IO Unit) : IO Unit := do
  let rejected ← try action; pure false catch _ => pure true
  ensure rejected "Expected manifest rejection"

def main : IO Unit := do
  let context := Hash.digest "fixed checker and input".toUTF8
  let a : Record := {kind := "leaf", payload := "leaf A".toUTF8}
  let b : Record := {kind := "node", payload := "node B".toUTF8}
  let c : Record := {kind := "node", payload := "node C".toUTF8}
  let (first, _) ← encode context #[a, b] 4096
  let (second, _) ← encode context #[c] 4096
  let manifest ← makeManifest context #[first, second]
  manifest.validate
  ensure (manifest.count == 3 && manifest.leaves == 1 && manifest.nodes == 2)
    "Manifest totals do not describe its packs"
  let refs := manifest.packs
  let p0a ← selectPack manifest refs[0]! first
    {manifest := manifest.identity, partition := 0, partitions := 2}
  let p0b ← selectPack manifest refs[1]! second
    {manifest := manifest.identity, partition := 0, partitions := 2}
  let p1a ← selectPack manifest refs[0]! first
    {manifest := manifest.identity, partition := 1, partitions := 2}
  let p1b ← selectPack manifest refs[1]! second
    {manifest := manifest.identity, partition := 1, partitions := 2}
  ensure (p0a.size == 1 && p0b.size == 1 && p1a.size == 1 && p1b.isEmpty)
    "Cross-pack assignments reset the global ordinal or overlap"
  let picked ← selectPack manifest refs[1]! second
    {manifest := manifest.identity, unitIds := #[second.records[0]!.id]}
  ensure (picked.size == 1) "Explicit assignment lost a unit in the second pack"
  rejects (do let _ ← makeManifest context #[first, first]; pure ())
  rejects ({manifest with count := 4}.validate)
  rejects ({manifest with packs := refs.reverse}.validate)
  rejects (do let _ ← selectPack manifest refs[0]! second {manifest := manifest.identity}; pure ())
  rejects (do let _ ← selectPack manifest refs[0]! first {manifest := context}; pure ())
  let corruptRef := {refs[0]! with leaves := 0, nodes := 2}
  let corrupt := {manifest with packs := refs.set! 0 corruptRef, leaves := 0, nodes := 3}
  rejects (do let _ ← selectPack corrupt corruptRef first {manifest := corrupt.identity}; pure ())
  IO.println "AUDIT_MANIFEST_TESTS_PASSED"
