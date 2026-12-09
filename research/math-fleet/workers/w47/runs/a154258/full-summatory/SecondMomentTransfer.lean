import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace A154258.FullMean

/-- A bound for the individual translated second moments controls their sum. -/
theorem translate_second_moment {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (r : ι → κ → ℝ) (budget : ℝ)
    (local_bound : ∀ j ∈ J, ∑ i ∈ I, (r i j)^2 ≤ budget) :
    ∑ i ∈ I, (∑ j ∈ J, r i j)^2 ≤ (J.card : ℝ)^2 * budget := by
  classical
  calc
    _ ≤ ∑ i ∈ I, (J.card : ℝ) * ∑ j ∈ J, (r i j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact sq_sum_le_card_mul_sum_sq
    _ = (J.card : ℝ) * ∑ j ∈ J, ∑ i ∈ I, (r i j)^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ (J.card : ℝ) * ∑ _j ∈ J, budget := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum local_bound) (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

/-- Excess first moment on a subset forces its cardinality through its second moment. -/
theorem excess_mass_cardinality {ι : Type*} (J : Finset ι) (a : ι → ℝ) (mass bound : ℝ)
    (positive : 0 ≤ mass) (lower : mass ≤ ∑ i ∈ J, a i)
    (upper : ∑ i ∈ J, (a i)^2 ≤ bound) :
    mass^2 ≤ (J.card : ℝ) * bound := by
  have nonnegative := positive.trans lower
  calc
    _ ≤ (∑ i ∈ J, a i)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (add_nonneg nonnegative positive)]
    _ ≤ (J.card : ℝ) * ∑ i ∈ J, (a i)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)

#print axioms translate_second_moment
#print axioms excess_mass_cardinality
end A154258.FullMean
