import Mathlib

namespace W57.DelaunayStrain

/-- Heron's polynomial is at least three on squared side excesses in [0,2]. -/
theorem heron_lower {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx2 : x ≤ 2) (hy2 : y ≤ 2) (hz2 : z ≤ 2) :
    3 ≤ 3 + 2*(x+y+z) + 2*(x*y+x*z+y*z) - (x^2+y^2+z^2) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx2),
    mul_nonneg hy (sub_nonneg.mpr hy2), mul_nonneg hz (sub_nonneg.mpr hz2),
    mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz]

/-- A linear strain charge when every squared side excess is at most 5/4. -/
theorem heron_short {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx2 : x ≤ 5/4) (hy2 : y ≤ 5/4) (hz2 : z ≤ 5/4) :
    (3/4)*(x+y+z) ≤ 2*(x+y+z) + 2*(x*y+x*z+y*z) - (x^2+y^2+z^2) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx2),
    mul_nonneg hy (sub_nonneg.mpr hy2), mul_nonneg hz (sub_nonneg.mpr hz2),
    mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz]

theorem strain_charge {a a0 s : ℝ}
    (ha : a0 ≤ a) (hsum : a+a0 ≤ 2)
    (h : (3/4)*s ≤ 16*(a^2-a0^2)) :
    s ≤ 50*(a-a0) := by
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hsum)
  nlinarith

/-- The opposite angle has negative dot product in the low-area long-edge branch. -/
theorem obtuse_dot {d x h : ℝ}
    (hd : 3/2 ≤ d) (hx : |x| ≤ 1/5) (hh0 : 0 ≤ h) (hh : h ≤ 3/5) :
    x^2 + h^2 - d^2/4 < 0 := by
  have hx₁ := (abs_le.mp hx).1
  have hx₂ := (abs_le.mp hx).2
  have hxlo : 0 ≤ (1/5:ℝ)+x := by linarith
  have hxhi : 0 ≤ (1/5:ℝ)-x := by linarith
  have hdlo : 0 ≤ d+3/2 := by linarith
  nlinarith [mul_nonneg hxlo hxhi,
    mul_nonneg hh0 (sub_nonneg.mpr hh),
    mul_nonneg (sub_nonneg.mpr hd) hdlo]

theorem high_gap {a0 : ℝ} (ha0 : 0 ≤ a0) (h : 16*a0^2 = 3) :
    1/100 < 9/20-a0 := by
  by_contra! hn
  have hlo : (11/25:ℝ) ≤ a0 := by linarith
  have hhi : 0 ≤ a0+11/25 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hhi]

theorem long_count {b B H L low : ℕ}
    (h₁ : low ≤ b+3*(B+H)) (h₂ : L ≤ low+H) :
    L ≤ b+3*B+4*H := by omega

end W57.DelaunayStrain
