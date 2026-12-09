import Mathlib

namespace Erdos552

/-- Retain the potentially negative signed cross term, then use its capacity. -/
theorem signed_class_cut_of_moments (n s u q a b eH eT eHT r : ℝ)
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ eH) (ht : 0 ≤ eT) (hc : eHT ≤ r)
    (h : u^2 ≤ n * (s^2 + q - 2*a^2*eH - 2*b^2*eT + 2*a*b*eHT)) :
    u^2 ≤ n * (s^2 + q + 2*a*b*r) := by
  have hx : 0 ≤ 2*a^2*eH := by positivity
  have hy : 0 ≤ 2*b^2*eT := by positivity
  have hz := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*a*b by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hn)

/-- The finite histogram forces a contradiction after bounding the cross term. -/
theorem signed_class_finite_contradiction (t n h : ℝ)
    (ht : 450000 ≤ t) (hn : n = (t+1)^2)
    (hh : 7*n/30-1 ≤ h)
    (hc : h*(160*t+416) ≤ n*(37*t+104+6*t/25)) : False := by
  have ht0 : 0 ≤ t := by linarith
  have hpos : 0 ≤ 160*t+416 := by linarith
  have hp := mul_le_mul_of_nonneg_right hh hpos
  have hgap : 160*t+416 < n := by
    rw [hn]
    nlinarith [sq_nonneg (t-450000), mul_nonneg ht0 (show 0 ≤ t-450000 by linarith)]
  have hc' : 0 < 7*t/75-104/15-1 := by linarith
  have hn' : 0 < n := by linarith
  have hg := mul_pos hn' hc'
  nlinarith

/-- Exact signed histogram gap; independent of the shift. -/
theorem signed_class_histogram_gap (c : ℚ) :
    2*(7/6 : ℚ)*((7/30 : ℚ)*(6*(c+3)-(c-3)))
      -(2*c+2)*(7/6 : ℚ)^2-(7/30 : ℚ)*37 = 7/90 := by
  ring

/-- The old waterfill dual value is strictly below its limiting threshold. -/
theorem signed_class_waterfill_gap (c : ℚ) :
    2*(c-9/23)+(8/15 : ℚ)*(9/23 : ℚ)^2+(7/30 : ℚ)*(78/23 : ℚ)^2
      = 2*c+2-2/115 := by
  ring

#print axioms Erdos552.signed_class_cut_of_moments
#print axioms Erdos552.signed_class_finite_contradiction
#print axioms Erdos552.signed_class_histogram_gap
#print axioms Erdos552.signed_class_waterfill_gap

end Erdos552
