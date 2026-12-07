import Mathlib

namespace W9061577.PadeGap

/-- A lower rational approximant to the same real root forces a gap between
possible integer multipliers. The separation hypothesis is the integer determinant. -/
theorem alternative (a r l q g u v residual : ℝ)
    (hq : 0<q) (hg : 0<g) (hv : 0<v) (hra : r<a) (hla : l<a)
    (sep : 1≤q*g*|r-l|)
    (source : 2*v^2*g^2*(a-r)<u)
    (approx : 3*v^2*q^3*(a-l)≤residual) :
    2*v^2*g < q*u ∨ 3*v^2*q^2 < residual*g := by
  rcases le_or_gt r l with h | h
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
    have hlt : 1<q*g*(a-r) := by
      have hh := mul_pos (mul_pos hq hg) (sub_pos.mpr hla)
      nlinarith
    have hh := mul_lt_mul_of_pos_right hlt (show 0<2*v^2*g by positivity)
    have hh' := mul_lt_mul_of_pos_left source hq
    nlinarith only [hh,hh']
  · right
    rw [abs_of_pos (sub_pos.mpr h)] at sep
    have hlt : 1<q*g*(a-l) := by
      have hh := mul_pos (mul_pos hq hg) (sub_pos.mpr hra)
      nlinarith
    have hh := mul_lt_mul_of_pos_right hlt (show 0<3*v^2*q^2 by positivity)
    have hh' := mul_le_mul_of_nonneg_right approx hg.le
    nlinarith only [hh,hh']

theorem residual_estimate {q a l v : ℝ} (hq : 0≤q) (hv : 0≤v)
    (hvl : v≤l) (hla : l≤a) :
    3*v^2*q^3*(a-l) ≤ q^3*(a^3-l^3) := by
  have hv₁ : v^2≤l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hvl) (by linarith : 0≤l+v)]
  have hv₂ : v^2≤a*l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hla) (by linarith : 0≤l)]
  have hv₃ : v^2≤a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hvl.trans hla)) (by linarith : 0≤a+v)]
  have h := mul_nonneg (show 0≤q^3*(a-l) by positivity)
    (show 0≤a^2+a*l+l^2-3*v^2 by linarith)
  nlinarith only [h]

theorem degree_one (u v : ℤ) :
    (u^3+v^3)*(3*v^3+u^3)^3-(v*(3*v^3+2*u^3))^3=u^9*(2*v^3+u^3) := by ring

theorem degree_two (u v : ℤ) :
    (u^3+v^3)*(54*v^6+45*v^3*u^3+5*u^6)^3 -
    (v*(54*v^6+63*v^3*u^3+14*u^6))^3 =
    u^15*(756*v^6+756*v^3*u^3+125*u^6) := by ring

end W9061577.PadeGap
