import GoFormal.CertificateBudget

/-! Shared strategies for state predicates, including history conditions.
Each child proof applies to every actual state satisfying its guard. The game
rank bounds continuations; source-file node counts are not game budgets. -/
namespace GoFormal.GameSpec.GuardedStrategyJoin
universe u v w
variable (g : GameSpec.{u, v, w}) (winner : Color) (goal : g.Result → Prop)
    (rank : g.State → Nat)

def Family (guard : g.State → Prop) : Prop :=
  ∀ s, guard s → Nonempty (g.Certificate winner goal s (rank s))

structure Child where
  guard : g.State → Prop
  strategy : Family g winner goal rank guard

def Covered (children : List (Child g winner goal rank)) (target : g.State) : Prop :=
  ∃ child ∈ children, child.guard target

variable {g winner goal rank}

theorem terminal {guard : g.State → Prop}
    (finished : ∀ s, guard s → g.Terminal s)
    (result : ∀ s, guard s → ∃ outcome, g.ResultAt s outcome)
    (good : ∀ s, guard s → ∀ outcome, g.ResultAt s outcome → goal outcome) :
    Family g winner goal rank guard := by
  intro s valid
  exact ⟨.stop (finished s valid) (result s valid) (good s valid)⟩

/-- All actual successors of the selected move must satisfy a proved child
guard. No native state equality or history summary is accepted as a proof. -/
theorem choose (decreases : ∀ {s t} {action : g.Action}, g.Step s action t → rank t < rank s)
    {guard : g.State → Prop} (action : g.Action)
    (children : List (Child g winner goal rank))
    (owner : ∀ s, guard s → g.controller s = .player winner)
    (enabled : ∀ s, guard s → ∃ t, g.Step s action t)
    (coverage : ∀ s, guard s → ∀ t, g.Step s action t → Covered g winner goal rank children t) :
    Family g winner goal rank guard := by
  intro s valid
  cases budget : rank s with
  | zero =>
      obtain ⟨t, step⟩ := enabled s valid
      have smaller := decreases step
      omega
  | succ n =>
      refine ⟨.choose (owner s valid) action (enabled s valid) ?_⟩
      intro t step
      apply Classical.choice
      obtain ⟨child, _, childGuard⟩ := coverage s valid t step
      obtain ⟨strategy⟩ := child.strategy t childGuard
      have smaller := decreases step
      exact ⟨strategy.weaken (by omega)⟩

/-- Every legal opponent action is covered at the actual source state,
including branches absent from a producer's particular history. -/
theorem respond (decreases : ∀ {s t} {action : g.Action}, g.Step s action t → rank t < rank s)
    {guard : g.State → Prop} (children : List (Child g winner goal rank))
    (owner : ∀ s, guard s → g.controller s ≠ .player winner)
    (enabled : ∀ s, guard s → ∃ action t, g.Step s action t)
    (coverage : ∀ s, guard s → ∀ action t, g.Step s action t → Covered g winner goal rank children t) :
    Family g winner goal rank guard := by
  intro s valid
  cases budget : rank s with
  | zero =>
      obtain ⟨action, t, step⟩ := enabled s valid
      have smaller := decreases step
      omega
  | succ n =>
      refine ⟨.respond (owner s valid) (enabled s valid) ?_⟩
      intro action t step
      apply Classical.choice
      obtain ⟨child, _, childGuard⟩ := coverage s valid action t step
      obtain ⟨strategy⟩ := child.strategy t childGuard
      have smaller := decreases step
      exact ⟨strategy.weaken (by omega)⟩

/-- Package a previously proved family for use by a parent proof. -/
def provedChild (guard : g.State → Prop) (proof : Family g winner goal rank guard) :
    Child g winner goal rank := ⟨guard, proof⟩

#print axioms choose
#print axioms respond
end GoFormal.GameSpec.GuardedStrategyJoin
