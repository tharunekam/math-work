import Mathlib

namespace VegaSparseHalfCertificate

/-- Two disjoint edge costs are controlled by squared upper bounds on the
masses of their two endpoint pairs. The signs of the caps follow from the
nonnegativity of the endpoint masses. -/
theorem two_component_cost_le_sum_caps
    (a b c r p q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hab : a + b ≤ p) (hcr : c + r ≤ q)
    (hpq : p ^ 2 + q ^ 2 ≤ (2 : ℝ) / 25) :
    2 * a * b + 2 * c * r ≤ (1 : ℝ) / 25 := by
  have hp : 0 ≤ p := le_trans (add_nonneg ha hb) hab
  have hq : 0 ≤ q := le_trans (add_nonneg hc hr) hcr
  have hpairs : 0 ≤ (p - (a + b)) * (p + (a + b)) :=
    mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hp (add_nonneg ha hb))
  have hqpairs : 0 ≤ (q - (c + r)) * (q + (c + r)) :=
    mul_nonneg (sub_nonneg.mpr hcr) (add_nonneg hq (add_nonneg hc hr))
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - r)]

/-- Balanced endpoint-pair caps for a half-mass set with residual mass.
No sign assumption on the discarded mass parameter `d` is needed. -/
theorem two_component_cost_le_balanced_caps
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ (1 : ℝ) / 2 - a - b - c - d)
    (hab : a + b ≤ (1 : ℝ) / 5)
    (habd : (3 : ℝ) / 10 ≤ a + b + d) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - a - b - c - d) ≤ (1 : ℝ) / 25 := by
  refine two_component_cost_le_sum_caps a b c
    ((1 : ℝ) / 2 - a - b - c - d) ((1 : ℝ) / 5) ((1 : ℝ) / 5)
    ha hb hc hr hab ?_ ?_
  · linarith
  · norm_num

end VegaSparseHalfCertificate
