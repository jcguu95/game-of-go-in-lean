import GoFormal.GoSemantics

/-! Executable equality of the complete Go state for exact-state proof units.
Board functions have finite domains, so equality is pointwise finite comparison.
Histories, phases, prisoners and agreement proposals are all included. -/
namespace GoFormal

deriving instance DecidableEq for Snapshot
deriving instance DecidableEq for State

end GoFormal
