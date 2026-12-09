import Mathlib

/-!
# Uniform isolated-vacancy rigidity: arithmetic interfaces

Candidate interfaces, not compiled. Analytic Korn and ring extension estimates
are separate obligations in UNIFORM-ISOLATED-VACANCY-RIGIDITY.md.
-/

namespace W57.IsolatedVacancyBudget

theorem zero_energy_of_small_displacement
    (Q T ε : ℝ)
    (hQnonneg : 0 ≤ Q)
    (hstrain : T ≤ 4 * ε * Q)
    (hkorn : Q ≤ 36 * T)
    (hsmall : ε < 1 / 144) :
    Q = 0 := by
  by_contra h
  have hp : 0 < Q := lt_of_le_of_ne hQnonneg (Ne.symm h)
  have hfactor : 0 < 1 - 144 * ε := by linarith
  have hpos := mul_pos hfactor hp
  nlinarith

theorem strengthened_component_budget
    (h hcoh surplus τ : ℕ)
    (hcharge : h + hcoh ≤ surplus)
    (hopt : surplus + 1 ≤ τ) :
    h + hcoh + 1 ≤ τ := by
  omega

end W57.IsolatedVacancyBudget
