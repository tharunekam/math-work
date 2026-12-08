import Applications.ShortInterval

/-! Check the analytic provider's advertised declaration after porting it to the OMA toolchain. -/

namespace Fleet687.Provider

theorem analytic_window (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ p : ℕ,
      p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε) :=
  RHStructure.exists_prime_short_interval_of_RH hRH hε

end Fleet687.Provider

#print axioms Fleet687.Provider.analytic_window
