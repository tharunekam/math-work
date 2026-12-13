import Mathlib

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace MO460505.Q84LargeClassBudget

-- Pointwise arithmetic bounds used in the geometric argument.
theorem chart_bounds (u e p t : ℤ)
    (hu : 0 ≤ u ∧ u ≤ 1) (he : 0 ≤ e ∧ e ≤ 3)
    (hp : 0 ≤ p ∧ p ≤ 4) (ht : 0 ≤ t ∧ t ≤ 6)
    (hc : 4 * p + 3 * t ≤ 3 * (2 + u + e)) :
    p * (p - 1) ≤ 2 * (u + 2 * e) ∧
    p * t ≤ u + 2 * e ∧
    p * (p - 1) + 2 * p * t ≤ 2 * (u + 3 * e) := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨he0, he3⟩ := he
  obtain ⟨hp0, hp4⟩ := hp
  obtain ⟨ht0, ht6⟩ := ht
  interval_cases u <;> interval_cases e <;> interval_cases p <;>
    interval_cases t <;> norm_num at *

-- Global necessary partition relaxation, with the two equality profiles.
theorem large_class_endpoints (s d t l f : ℤ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : 0 ≤ t ∧ t ≤ 15)
    (hl : 0 ≤ l ∧ l ≤ 5) (hf : 0 ≤ f ∧ f ≤ 1)
    (hlarge : 1 ≤ l + f) (hfive : f = 0 ∨ l ≤ 3)
    (hsum : s + 2 * d + 3 * t + 4 * l + 5 * f = 45)
    (hcap : t + l + f ≤ 12)
    (hbudget : 5 * l + 9 * f ≤ 30)
    (hpair : (l + f) * (l + f - 1) ≤ 26)
    (hcross : (l + f) * t ≤ 13)
    (hcombined : (l + f) * (l + f - 1) + 2 * (l + f) * t ≤ 32)
    (hres : 6 ≤ s + l + d + f)
    (hres6 : s + l + d + f = 6 → s + l = 3 ∧ d + f = 3)
    (hmoment : 4 * (d + 3 * t + 6 * l + 10 * f) ≤ 225)
    (hmoment6 : s + l + d + f = 6 → 4 * (d + 3 * t + 6 * l + 10 * f) + 33 ≤ 225) :
    d + 3 * t + 6 * l + 10 * f ≤ 45 ∧
    (d + 3 * t + 6 * l + 10 * f = 45 →
      (s = 3 ∧ d = 2 ∧ t = 11 ∧ l = 0 ∧ f = 1) ∨
      (s = 0 ∧ d = 11 ∧ t = 2 ∧ l = 3 ∧ f = 1)) := by
  obtain ⟨hf0, hf1⟩ := hf
  obtain ⟨hl0, hl5⟩ := hl
  obtain ⟨ht0, ht15⟩ := ht
  interval_cases f <;> interval_cases l <;> interval_cases t <;>
    norm_num at * <;> omega

theorem residual_seventeen (r : ℤ) (hr : r ≤ 18) (hl : 17 ≤ r)
    (hdiv : r % 3 = 0) : r = 18 := by omega

theorem endpoint_line_conflict (ell : ℤ) (h1 : 7 ≤ ell) (h2 : ell ≤ 2) :
    False := by omega

end MO460505.Q84LargeClassBudget

#print axioms MO460505.Q84LargeClassBudget.chart_bounds
#print axioms MO460505.Q84LargeClassBudget.large_class_endpoints
#print axioms MO460505.Q84LargeClassBudget.residual_seventeen
#print axioms MO460505.Q84LargeClassBudget.endpoint_line_conflict
