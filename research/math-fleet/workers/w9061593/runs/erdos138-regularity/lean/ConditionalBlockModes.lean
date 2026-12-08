import CubicInverseCore

namespace E138Regularity.Higher

open scoped BigOperators

/-- Conditional independence between complementary parts of a balanced
arrangement bounds the error of its modal prediction for either part. -/
theorem conditional_mode_defect_le_total {I : Type*} [Fintype I] (a b : I → ℝ)
    (mode : I) (maximum : ∀ i, a i ≤ a mode) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, a i) * (∑ i, b i) - a mode * (∑ i, b i) ≤
      (∑ i, a i) * (∑ i, b i) - ∑ i, a i * b i := by
  have dot : (∑ i, a i * b i) ≤ a mode * (∑ i, b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (maximum i) (hb i))
  linarith

/-- Two children and their parent agree algebraically whenever all three
empirical block predictions succeed. -/
theorem three_conditional_predictions {H : Type*} [Add H] [DecidableEq H]
    (x y a b c : H) :
    (if a + b = c then (0 : ℝ) else 1) ≤ (if x = a then 0 else 1) +
      (if y = b then 0 else 1) + (if x + y = c then 0 else 1) := by
  by_cases ha : x = a <;> by_cases hb : y = b <;> by_cases hc : x + y = c <;>
    by_cases hd : a + b = c <;> simp_all
  all_goals norm_num

/-- All three predictions use the same physical collision weighting. -/
theorem empirical_merge_error {I : Type*} [Fintype I] (weight f g h bad : I → ℝ)
    (nw : ∀ i, 0 ≤ weight i) (rel : ∀ i, bad i ≤ f i + g i + h i) (eta : ℝ)
    (e1 : (∑ i, weight i * f i) ≤ eta) (e2 : (∑ i, weight i * g i) ≤ eta)
    (e3 : (∑ i, weight i * h i) ≤ eta) :
    (∑ i, weight i * bad i) ≤ 3 * eta := by
  have bound : (∑ i, weight i * bad i) ≤ ∑ i, weight i * (f i + g i + h i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rel i) (nw i))
  simp only [mul_add, Finset.sum_add_distrib] at bound
  linarith

end E138Regularity.Higher
