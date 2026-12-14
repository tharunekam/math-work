import Mathlib

namespace Erdos552

theorem far_rounding_low_gap (x a b : ℝ) :
    (x - a * (1-a) - b^2) -
      (x-b-(a-b)*(1-a+b)) = 2*b*(a-b) := by
  ring

theorem far_rounding_high_gap (x a b : ℝ) :
    (x - a * (1-a) - b^2) -
      (x-b-(a+1-b)*(b-a)) = 2*(1-b)*(b-a) := by
  ring

theorem far_rounding_low_envelope (x a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    x-b-(a-b)*(1-a+b) + a*b ≤ x-a*(1-a) := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hba)]

theorem far_rounding_high_envelope (x a b : ℝ) (hab : a ≤ b) (hb : b ≤ 1) :
    x-b-(a+1-b)*(b-a) + a*b + (b-a) ≤ x-a*(1-a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)]

theorem far_rounding_joint (a b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    b^2 + 2*b*max 0 (a-b) + 2*(1-b)*max 0 (b-a) ≥
      a*b + max 0 (b-a) := by
  by_cases h : b ≤ a
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr h)]
  · have h' : a ≤ b := le_of_not_ge h
    rw [max_eq_left (sub_nonpos.mpr h'), max_eq_right (sub_nonneg.mpr h')]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hb1)]

theorem far_rounding_mean_envelope (κ p τ : ℝ)
    (h₁ : κ + (1/2-p)*τ ≤ 5/4-2*p+p^2)
    (h₂ : κ + (1/2-p)*τ + (τ-(1/2-p)) ≤ 5/4-2*p+p^2) :
    κ + (1/2-p)*τ + max 0 (τ-(1/2-p)) ≤ 5/4-2*p+p^2 := by
  by_cases h : 0 ≤ τ-(1/2-p)
  · rw [max_eq_right h]
    exact h₂
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

theorem far_rounding_separation :
    (107/100 : ℝ) + (2/5)^2 ≤ 5/4 ∧
    (107/100 : ℝ) + (1/2)*(2/5) > 5/4 := by
  norm_num

end Erdos552

#print axioms Erdos552.far_rounding_low_gap
#print axioms Erdos552.far_rounding_high_gap
#print axioms Erdos552.far_rounding_low_envelope
#print axioms Erdos552.far_rounding_high_envelope
#print axioms Erdos552.far_rounding_joint
#print axioms Erdos552.far_rounding_mean_envelope
#print axioms Erdos552.far_rounding_separation
