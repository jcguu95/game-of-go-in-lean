import GoFormal.Certificate

namespace GoFormal.GameSpec
universe u v w
variable (g : GameSpec.{u, v, w})

/-- Opposing bounded strategies have a common possible terminal result. This
holds with environment turns, nondeterministic transitions and multiple results. -/
theorem Certificate.compatible {first second : Color} (different : first ≠ second)
    {lower upper : g.Result → Prop} {s n k}
    (a : g.Certificate first lower s n) (b : g.Certificate second upper s k) :
    ∃ t o, g.ResultAt t o ∧ lower o ∧ upper o := by
  induction a generalizing k with
  | stop terminal hasResult good =>
      obtain ⟨o, result⟩ := hasResult
      exact ⟨_, o, result, good o result, (b.at_terminal g second upper terminal).2 o result⟩
  | @choose s n owner action enabled next ih =>
      cases b with
      | stop terminal _ _ =>
          obtain ⟨t, step⟩ := enabled
          exact False.elim (g.terminal_no_step terminal step)
      | choose otherOwner otherAction otherEnabled otherNext =>
          have equal : first = second := Controller.player.inj (owner.symm.trans otherOwner)
          exact False.elim (different equal)
      | respond otherOwner otherEnabled otherNext =>
          obtain ⟨t, step⟩ := enabled
          exact ih t step (otherNext action t step)
  | @respond s n owner enabled next ih =>
      cases b with
      | stop terminal _ _ =>
          obtain ⟨m, t, step⟩ := enabled
          exact False.elim (g.terminal_no_step terminal step)
      | choose otherOwner action otherEnabled otherNext =>
          obtain ⟨t, step⟩ := otherEnabled
          exact ih action t step (otherNext t step)
      | respond otherOwner otherEnabled otherNext =>
          obtain ⟨m, t, step⟩ := enabled
          exact ih m t step (otherNext m t step)

/-- Disjoint objectives cannot both be forced by opposing players. -/
theorem Certificate.incompatible {first second : Color} (different : first ≠ second)
    {lower upper : g.Result → Prop} (disjoint : ∀ o, lower o → upper o → False)
    {s n k} (a : g.Certificate first lower s n) (b : g.Certificate second upper s k) : False := by
  obtain ⟨_, o, _, lo, hi⟩ := a.compatible g different b
  exact disjoint o lo hi

end GoFormal.GameSpec
