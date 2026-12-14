import Mathlib

namespace Erdos552

theorem far_mix_low_error (a b : ℝ) (hb : 0 ≤ b) (h : 2*b ≤ a) :
    a*b ≤ 2*b*(a-b) := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]

theorem far_mix_middle_error (a b : ℝ) (h₁ : a ≤ 2*b) (h₂ : b ≤ a) :
    a*(a-b) ≤ 2*b*(a-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem far_mix_high_error (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (h : a ≤ b) :
    a*(b-a) ≤ 2*(b-a)*(2-b) := by
  have h' : 0 ≤ 2*(2-b)-a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) h']

theorem far_mix_duality (a b : ℝ) :
    b^2 + 2*b*(a-b) - ((a+1)*b-a) =
      ((1-b)-(1-a))*(2-(1-b)) := by
  ring

theorem far_mix_capacity (a z y e delta : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz : z ≤ a)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hlo : -e ≤ a*(z-y)) (hhi : a*(z-y) ≤ e)
    (hcap : a*y-y^2 ≤ e) (herr : a*e ≤ 2*delta) :
    a^2*(a*z)-(a*z)^2 ≤ 2*(a+1)*delta := by
  have hcl : -1 ≤ a-z-y := by linarith
  have hcu : a-z-y ≤ 1 := by linarith
  have hd : a*(z-y)*(a-z-y) ≤ e := by
    by_cases h : 0 ≤ a*(z-y)
    · have hm := mul_le_mul_of_nonneg_left hcu h
      nlinarith only [hm,hhi]
    · have hm := mul_le_mul_of_nonpos_left hcl (le_of_not_ge h)
      nlinarith only [hm,hlo]
  have hc := mul_le_mul_of_nonneg_left hcap ha
  have h₅ : a*(a*z-z^2) ≤ (a+1)*e := by
    nlinarith only [hd,hc]
  have h₆ := mul_le_mul_of_nonneg_left h₅ ha
  have h₇ := mul_le_mul_of_nonneg_left herr (show 0 ≤ a+1 by linarith)
  nlinarith only [h₆,h₇]

end Erdos552

#print axioms Erdos552.far_mix_low_error
#print axioms Erdos552.far_mix_middle_error
#print axioms Erdos552.far_mix_high_error
#print axioms Erdos552.far_mix_duality
#print axioms Erdos552.far_mix_capacity
