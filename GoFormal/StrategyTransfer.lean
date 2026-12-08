import GoFormal.Certificate

namespace GoFormal.GameSpec
universe u v w u' v' w'

/-- Obligations for transferring a winning strategy between different games.
Target opponent moves may be a strict subset of source moves. Source winner
choices must remain enabled; all target nondeterministic successors need source
witnesses. Terminal goals need a separate proved transfer, including a result. -/
structure StrategySimulation (g : GameSpec.{u,v,w}) (h : GameSpec.{u',v',w'})
    (winner : Color) (sourceGoal : g.Result → Prop) (targetGoal : h.Result → Prop) where
  Related : g.State → h.State → Prop
  owner : ∀ {s t}, Related s t → g.controller s = h.controller t
  terminal : ∀ {s t}, Related s t → g.Terminal s →
    (∃ o, g.ResultAt s o) → (∀ o, g.ResultAt s o → sourceGoal o) →
    h.Terminal t ∧ (∃ o, h.ResultAt t o) ∧ (∀ o, h.ResultAt t o → targetGoal o)
  choose : ∀ {s t} (a : g.Action), Related s t →
    g.controller s = .player winner → (∃ s', g.Step s a s') →
    ∃ b, (∃ t', h.Step t b t') ∧
      ∀ t', h.Step t b t' → ∃ s', g.Step s a s' ∧ Related s' t'
  respond : ∀ {s t t'} (b : h.Action), Related s t →
    g.controller s ≠ .player winner → h.Step t b t' →
    ∃ a s', g.Step s a s' ∧ Related s' t'
  progress : ∀ {s t}, Related s t → (∃ a s', g.Step s a s') →
    ∃ b t', h.Step t b t'

variable {g : GameSpec.{u,v,w}} {h : GameSpec.{u',v',w'}}
    {winner : Color} {sourceGoal : g.Result → Prop} {targetGoal : h.Result → Prop}

/-- Transfers the full bounded strategy, not only its principal variation. -/
theorem Certificate.transfer (simulation : StrategySimulation g h winner sourceGoal targetGoal)
    {s t n} (source : g.Certificate winner sourceGoal s n) (related : simulation.Related s t) :
    Nonempty (h.Certificate winner targetGoal t n) := by
  classical
  induction source generalizing t with
  | stop terminal hasResult good =>
      obtain ⟨terminal', hasResult', good'⟩ := simulation.terminal related terminal hasResult good
      exact ⟨.stop terminal' hasResult' good'⟩
  | choose owner action enabled next ih =>
      obtain ⟨move, enabled', coverage⟩ := simulation.choose action related owner enabled
      refine ⟨.choose ((simulation.owner related).symm.trans owner) move enabled' ?_⟩
      intro t' step
      exact Classical.choice (by
        obtain ⟨s', sourceStep, related'⟩ := coverage t' step
        exact ih s' sourceStep related')
  | respond owner enabled next ih =>
      refine ⟨.respond (fun equal => owner ((simulation.owner related).trans equal))
        (simulation.progress related enabled) ?_⟩
      intro move t' step
      exact Classical.choice (by
        obtain ⟨a, s', sourceStep, related'⟩ := simulation.respond move related owner step
        exact ih a s' sourceStep related')

/-- Removing opponent options is sound when selected winner moves retain at
least one successor and the target game does not introduce a nonterminal deadlock. -/
theorem Certificate.restrict (g : GameSpec.{u,v,w}) (winner : Color) (goal : g.Result → Prop)
    (allowed : g.State → g.Action → g.State → Prop)
    (keep : ∀ s a, g.controller s = .player winner → (∃ t, g.Step s a t) →
      ∃ t, g.Step s a t ∧ allowed s a t)
    (progress : ∀ s, (∃ a t, g.Step s a t) → ∃ a t, g.Step s a t ∧ allowed s a t)
    {s n} (source : g.Certificate winner goal s n) :
    Nonempty ((g.restrict allowed).Certificate winner goal s n) := by
  let simulation : StrategySimulation g (g.restrict allowed) winner goal goal := {
    Related := fun s t => s = t
    owner := by intro s t equal; subst t; rfl
    terminal := by intro s t equal term hasResult good; subst t; exact ⟨term, hasResult, good⟩
    choose := by
      intro s t a equal owner enabled
      subst t
      obtain ⟨s', step, permitted⟩ := keep s a owner enabled
      exact ⟨a, ⟨s', step, permitted⟩, fun t' targetStep => ⟨t', targetStep.1, rfl⟩⟩
    respond := by
      intro s t t' b equal owner step
      subst t
      exact ⟨b, t', step.1, rfl⟩
    progress := by
      intro s t equal enabled
      subst t
      exact progress s enabled }
  exact source.transfer simulation rfl

#print axioms Certificate.transfer
#print axioms Certificate.restrict
end GoFormal.GameSpec
