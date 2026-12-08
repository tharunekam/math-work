import Mathlib.Tactic

open Finset

namespace E138Regularity.GowersIndicatorTransfer

/-- Replacing each bounded vertex on one original cube changes its
real product by at most the sum of the vertex perturbations. -/
theorem bounded_cube_product_error {ι : Type*} (t : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ t, f i) - ∏ i ∈ t, g i| ≤ ∑ i ∈ t, |f i - g i| := by
  classical
  have bounded (s : Finset ι) : |∏ i ∈ s, f i| ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, abs_mul]
      simpa using mul_le_mul (hf a) ih (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have pieces :
        f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
          (f a - g a) * (∏ i ∈ s, f i) +
            g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [pieces]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply add_le_add
    · simpa using mul_le_mul_of_nonneg_left (bounded s) (abs_nonneg (f a - g a))
    · calc
        _ ≤ 1 * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| :=
          mul_le_mul_of_nonneg_right (hg a) (abs_nonneg _)
        _ ≤ _ := by simpa using ih

/-- A lower expectation of the genuine sampled cube and an upper bound
for simultaneous AP-test failure give ONE outcome passing both. -/
theorem exists_good_outcome_with_cube {Ω : Type*} [Fintype Ω]
    (w score : Ω → ℝ) (bad : Finset Ω) (threshold : ℝ)
    (weight : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (bounded : ∀ x, score x ≤ 1) (pos : 0 ≤ threshold)
    (lower : threshold + ∑ x ∈ bad, w x < ∑ x, w x * score x) :
    ∃ x, x ∉ bad ∧ threshold < score x := by
  classical
  by_contra none
  push_neg at none
  have point (x : Ω) : w x * score x ≤ w x * threshold + (if x ∈ bad then w x else 0) := by
    by_cases hx : x ∈ bad
    · rw [if_pos hx]
      have top := mul_le_mul_of_nonneg_left (bounded x) (weight x)
      have extra := mul_nonneg (weight x) pos
      linarith
    · rw [if_neg hx, add_zero]
      exact mul_le_mul_of_nonneg_left (none x hx) (weight x)
  have upper := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib, ← sum_mul, total, one_mul] at upper
  have mass : (∑ x, if x ∈ bad then w x else 0) = ∑ x ∈ bad, w x := by
    rw [← Finset.sum_filter]
    simp
  rw [mass] at upper
  exact (not_lt_of_ge upper) lower

/-- The empirical centering error and the total test error can be
subtracted from the indicator partition's actual absolute discrepancy. -/
theorem transfer_partition_discrepancy {ι : Type*} [Fintype ι]
    (f indicator error : ι → ℝ)
    (physical : ∀ i, 2 * indicator i = f i + error i) :
    2 * ∑ i, |indicator i| ≤ (∑ i, |f i|) + ∑ i, |error i| := by
  have cell (i : ι) : 2 * |indicator i| ≤ |f i| + |error i| := by
    calc
      _ = |2 * indicator i| := by rw [abs_mul]; norm_num
      _ = _ := congrArg abs (physical i)
      _ ≤ _ := abs_add_le _ _
  have bound := sum_le_sum (s := univ) (fun i _ => cell i)
  rwa [← mul_sum, sum_add_distrib] at bound

end E138Regularity.GowersIndicatorTransfer
