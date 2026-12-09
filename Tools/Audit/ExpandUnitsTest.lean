import Tools.Audit.ExpandUnits
import GoFormal.UnitDagCheckerSmoke
open GoFormal GoFormal.GameSpec GoFormal.GameSpec.UnitDagCheckerSmoke

def main : IO Unit := do
  let raw : Array (RankedDagChecker.Node Unit Empty) :=
    #[.terminal, .choose () [0]]
  let cut (_ : Empty) (_ : Bool) : Bool := false
  let buffer ← IO.mkRef ({} : GoFormal.Audit.ExpandUnits.Buffer Bool Unit Empty)
  let commits ← IO.mkRef ([] : List Nat)
  let checkedRun := fun state index => GoFormal.Audit.ExpandUnits.expand
    backend .black goal cut raw (fun _ => "intentionally-colliding-key")
    10 buffer state index 1 (fun saved => do
    unless UnitDagChecker.checkRange backend .black goal cut saved.entries 0 saved.entries.size do
      throw (IO.userError "Checkpoint received an invalid prefix")
    commits.modify (· ++ [saved.entries.size]))
  unless (← checkedRun false 0) == some 0 do throw (IO.userError "Terminal expansion failed")
  unless (← checkedRun true 0) == none do throw (IO.userError "Cache merged different states")
  unless (← checkedRun true 1) == some 1 do throw (IO.userError "Legal strategy expansion failed")
  unless (← commits.get) == [1, 2] do throw (IO.userError "Checkpoint callback missed committed units")
  let saved ← buffer.get
  unless saved.entries.size == 2 && saved.origins == #[0, 1] &&
    UnitDagChecker.checkRange backend .black goal cut saved.entries 0 2 do
    throw (IO.userError "Expanded obligations failed the independent checker")
  let invalid : Array (RankedDagChecker.Node Unit Empty) :=
    #[.terminal, .choose () [1]]
  let fresh ← IO.mkRef ({} : GoFormal.Audit.ExpandUnits.Buffer Bool Unit Empty)
  unless (← GoFormal.Audit.ExpandUnits.expand backend .black goal cut invalid
    (fun _ => "key") 10 fresh true 1) == none do
    throw (IO.userError "Non-decreasing raw reference accepted")
  IO.println "AUDIT_EXPAND_UNITS_TESTS_PASSED"
