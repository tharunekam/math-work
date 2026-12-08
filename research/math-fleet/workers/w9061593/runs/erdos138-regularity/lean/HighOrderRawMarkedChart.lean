import CubicInverseCore

namespace E138Regularity.Higher

theorem raw_high_moment_tail {I : Type*} (T : Finset I) (z : I → ℝ)
    (τ : ℝ) (l : ℕ) (hz : ∀ i ∈ T, 0 ≤ z i)
    (small : ∀ i ∈ T, z i ≤ τ) :
    (∑ i ∈ T, (z i)^(l+2)) ≤ τ^l * ∑ i ∈ T, (z i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz i hi) (small i hi) _) (sq_nonneg _)

theorem high_moment_uniform_transport_budget (a η residual phaseBound tail : ℝ)
    (large : phaseBound ≤ η*a/32) (small : tail ≤ η*a/128)
    (decompose : residual ≤ phaseBound+2*tail) (budget_nonnegative : 0 ≤ η*a) : residual ≤ η*a/16 := by linarith

end E138Regularity.Higher
