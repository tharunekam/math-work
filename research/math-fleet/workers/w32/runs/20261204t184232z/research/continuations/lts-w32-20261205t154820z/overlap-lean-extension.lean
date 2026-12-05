import Mathlib

open scoped BigOperators

namespace Fleet661

/-- The weighted two-term inequality underlying adaptive overlap budgets. -/
theorem overlap_weighted_two_term (c x y : ℝ) (hc : 0 ≤ c) :
    2 * (c * (x * y)) ≤ c * x^2 + c * y^2 := by
  nlinarith only [mul_nonneg hc (sq_nonneg (x-y))]

/-- A symmetric nonnegative matrix quadratic form is bounded by its
weighted row sums. This is the finite algebra, not a norm moment estimate. -/
theorem overlap_symmetric_row_sum_bound {ι : Type*} (S : Finset ι)
    (c : ι → ι → ℝ) (x : ι → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ c i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, c i j = c j i) :
    (∑ i ∈ S, ∑ j ∈ S, c i j * (x i * x j)) ≤
      ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
  have hsum :
      (∑ i ∈ S, ∑ j ∈ S, 2 * (c i j * (x i * x j))) ≤
        ∑ i ∈ S, ∑ j ∈ S, (c i j * (x i)^2 + c i j * (x j)^2) :=
    Finset.sum_le_sum fun i hi =>
      Finset.sum_le_sum fun j hj => overlap_weighted_two_term _ _ _ (hn i hi j hj)
  have hl :
      (∑ i ∈ S, ∑ j ∈ S, 2 * (c i j * (x i * x j))) =
        2 * (∑ i ∈ S, ∑ j ∈ S, c i j * (x i * x j)) := by
    simp only [Finset.mul_sum]
  have h1 :
      (∑ i ∈ S, ∑ j ∈ S, c i j * (x i)^2) =
        ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
  have h2 :
      (∑ i ∈ S, ∑ j ∈ S, c i j * (x j)^2) =
        ∑ i ∈ S, (∑ j ∈ S, c i j) * (x i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  rw [hl] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [h1, h2] at hsum
  linarith

end Fleet661
