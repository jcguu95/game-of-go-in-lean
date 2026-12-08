import GoFormal.Certificate

namespace GoFormal.GameSpec
universe u v w
variable {g : GameSpec.{u,v,w}} {winner : Color} {goal : g.Result → Prop}

/-- Increasing a strategy's transition budget changes none of its choices or
coverage obligations. Terminal certificates can use any remaining budget. -/
noncomputable def Certificate.weaken {s n k} (certificate : g.Certificate winner goal s n)
    (bound : n ≤ k) : g.Certificate winner goal s k := by
  induction certificate generalizing k with
  | stop terminal hasResult good => exact .stop terminal hasResult good
  | choose owner action enabled next ih =>
      cases k with
      | zero => omega
      | succ k => exact .choose owner action enabled (fun t step => ih t step (by omega))
  | respond owner enabled next ih =>
      cases k with
      | zero => omega
      | succ k => exact .respond owner enabled (fun m t step => ih m t step (by omega))

#print axioms Certificate.weaken
end GoFormal.GameSpec
