import Mathlib

/-! # Finite algebra for the secondary term in the interval B₃ upper estimate -/

namespace W34WhiteLogAlgebra

theorem square_completion {c m L e h ε K : ℝ} (hm : 0 < m) (hh : 0 < h)
    (he : 0 ≤ e)
    (hfinite : (c+e)*m^3 ≤ 2*L + 2*m^2*((1+ε)*K +
      (1+1/ε)*Real.sqrt (2*e/h))) :
    c*m^3 ≤ 2*L+2*(1+ε)*m^2*K+2*m*(1+1/ε)^2/h := by
  have hr : (Real.sqrt (2*e/h))^2 = 2*e/h := Real.sq_sqrt (by positivity)
  have hsq := sq_nonneg (m*h*Real.sqrt (2*e/h)-2*(1+1/ε))
  have hmul := mul_nonneg hm.le hsq
  have hf := mul_le_mul_of_nonneg_right hfinite (show 0 ≤ 2*h by positivity)
  have hr' : h*(Real.sqrt (2*e/h))^2 = 2*e := by rw [hr]; field_simp
  have hscaled := congrArg (fun y : ℝ => m^3*h*y) hr'
  calc
    c*m^3 ≤ (2*L*h+2*(1+ε)*m^2*K*h+2*m*(1+1/ε)^2)/h := by
      apply (le_div_iff₀ hh).mpr
      nlinarith only [hf,hmul,hscaled]
    _ = (2*L+2*(1+ε)*m^2*K+2*m*(1+1/ε)^2/h) := by field_simp

theorem mellin_constant (pival : ℝ) :
    (1/2)*pival^2+(1/8)*(2*pival^2)=3*pival^2/4 := by ring

theorem numerical_ceiling {c pival : ℝ} (hc : (0.5746 : ℝ) ≤ c)
    (hpival : (3.1415 : ℝ) ≤ pival) :
    2/(9*c)*Real.sqrt (8*c/(3*pival^2)) < 0.153 := by
  have hc₀ : 0 < c := by linarith
  have hp₀ : 0 < pival := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ 8*c/(3*pival^2) by positivity)
  have hpival₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) hpival 2
  have hprod := mul_le_mul hc hpival₂ (by norm_num : (0:ℝ) ≤ 3.1415^2) hc₀.le
  have hcoef : 32 < (0.153:ℝ)^2 * 243*c*pival^2 := by nlinarith only [hprod]
  have hn : (2/(9*c)*Real.sqrt (8*c/(3*pival^2)))^2 < (0.153:ℝ)^2 := by
    calc
      _ = 32/(243*c*pival^2) := by
        rw [mul_pow, hs]
        field_simp
        ring
      _ < _ := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hcoef])
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.153) h 2
  linarith only [hn,hh]

end W34WhiteLogAlgebra
