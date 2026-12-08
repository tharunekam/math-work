import Mathlib

open scoped BigOperators

namespace W163.ScalarRankQuotient

/-- When the difference of two exceptional coefficients is killed by the
profile projection, their projected shifts are identical. -/
theorem same_projected_shift {E G : Type*}
    [AddCommGroup E] [AddCommGroup G]
    (p : E →+ G) (a b : E) (h : p (a - b) = 0) :
    p a = p b := by
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

/-- A shifted profile correlation never exceeds the collision mass.
This holds for arbitrary real weights, not just probabilities. -/
theorem shifted_correlation_le_collision {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (μ : ι → ℝ) :
    (∑ i, μ i * μ (σ i)) ≤ ∑ i, (μ i)^2 := by
  have hperm : (∑ i, (μ (σ i))^2) = ∑ i, (μ i)^2 :=
    Fintype.sum_equiv σ (fun i => (μ (σ i))^2)
      (fun i => (μ i)^2) (fun _ => rfl)
  have hsum : (∑ i, 2 * (μ i * μ (σ i))) ≤
      ∑ i, (μ i)^2 + (μ (σ i))^2 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (μ i - μ (σ i))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hperm] at hsum
  linarith

#print axioms same_projected_shift
#print axioms shifted_correlation_le_collision

end W163.ScalarRankQuotient
