import Mathlib

namespace Erdos552
open scoped BigOperators

/-- The elementary nonnegative-weight optimization inequality. -/
theorem degree_weight_pointwise (j t f : ℝ) (hf : 0 ≤ f) :
    2*(j-t)*f-f^2 ≤ (max (j-t) 0)^2 := by
  by_cases h : 0 ≤ j-t
  · rw [max_eq_left h]
    nlinarith only [sq_nonneg (f-(j-t))]
  · have h' : j-t ≤ 0 := le_of_not_ge h
    rw [max_eq_right h']
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h' hf, sq_nonneg f]

/-- Sum of the pointwise optimization inequalities. -/
theorem degree_weight_sum {ι : Type*} (s : Finset ι) (j f : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, (2*(j i-t)*f i-(f i)^2)) ≤
      ∑ i ∈ s, (max (j i-t) 0)^2 := by
  exact Finset.sum_le_sum (fun i hi => degree_weight_pointwise (j i) t (f i) (hf i hi))

/-- At the optimizing weights the incidence bound cancels exactly. -/
theorem degree_weight_cancel (N t Q : ℝ) (hpos : 0 < t^2+Q)
    (h : (t^2+Q)^2 ≤ N*(t^2+Q)) : t^2+Q ≤ N := by
  by_contra! hn
  have hmul : 0 < (t^2+Q-N)*(t^2+Q) := mul_pos (sub_pos.mpr hn) hpos
  nlinarith only [h, hmul]

/-- Exact rational separation of the example histogram. -/
theorem degree_weight_histogram_gap (m : ℝ) :
    2*(m-30/13) + (29/100 : ℝ)*(30/13)^2 + (1/10 : ℝ)*(43/13)^2 =
      2*m-2+3/130 := by ring

end Erdos552

#print axioms Erdos552.degree_weight_pointwise
#print axioms Erdos552.degree_weight_sum
#print axioms Erdos552.degree_weight_cancel
#print axioms Erdos552.degree_weight_histogram_gap
