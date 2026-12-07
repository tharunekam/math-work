import Mathlib

namespace W9061577.HeightToTotal

private theorem three_amgm (u v w : ℤ) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    27*u*v*w ≤ (u+v+w)^3 := by
  have hd : 0 ≤ v-u := by omega
  have he : 0 ≤ w-v := by omega
  have id : (u+v+w)^3 - 27*u*v*w =
      9*u*((v-u)^2 + (v-u)*(w-v) + (w-v)^2) + (2*(v-u)+(w-v))^3 := by ring
  have h : 0 ≤ 9*u*((v-u)^2 + (v-u)*(w-v) + (w-v)^2) + (2*(v-u)+(w-v))^3 := by positivity
  omega

theorem amgm_barrier (T C e : ℤ) (hT : 125 ≤ T) (he : -210768 ≤ e)
    (hC : 24*C = T^3-T+e) : T^3 < 27*C := by
  have h₁ : 0 ≤ T-125 := by omega
  have h₂ : 0 ≤ T^2+125*T+15616 := by nlinarith [sq_nonneg T]
  nlinarith [mul_nonneg h₁ h₂]

/-- Sorted pair semisums above the AM–GM barrier consist of two negative values
and one positive value. -/
theorem signs (u v w : ℤ) (huv : u ≤ v) (hvw : v ≤ w)
    (hT : 0 < u+v+w) (hC : (u+v+w)^3 < 27*u*v*w) : v < 0 ∧ 0 < w := by
  have hw : 0 < w := by omega
  have hu : u < 0 := by
    by_contra! h
    exact (not_lt_of_ge (three_amgm u v w h huv hvw)) hC
  have hpos : 0 < u*v*w := by nlinarith [pow_pos hT 3]
  constructor
  · by_contra! hv
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu.le hv) hw.le)) hpos
  · exact hw

/-- The smallest negative semisum magnitude a satisfies a ≤ b, and the largest
original absolute coordinate is T+2(a+b). A lower bound A for a gives a sharp
one-variable bound on this largest coordinate. -/
theorem quadratic (A a b T : ℤ) (hA : 0 ≤ A) (ha : A ≤ a) (hb : a ≤ b)
    (hT : 0 ≤ T) :
    A*((T+2*(a+b)-A)^2-(T+A)^2) ≤ 4*a*b*(T+a+b) := by
  have h₁ : 0 ≤ a-A := by omega
  have h₂ : 0 ≤ b-A := by omega
  have h₃ : 0 ≤ T+a+b := by omega
  nlinarith [mul_nonneg (mul_nonneg h₁ h₂) h₃]

theorem transfer (A a b T B E : ℤ) (hA : 0 < A) (ha : A ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (hB : A ≤ B)
    (hprod : 24*a*b*(T+a+b) ≤ T^3 - T + E)
    (hcap : T^3 - T + E ≤ 6*A*((B-A)^2-(T+A)^2)) : T+2*(a+b) ≤ B := by
  have hquad := quadratic A a b T hA.le ha hab hT
  have hco : 0 < 6*A := by omega
  have hmul : 6*A*((T+2*(a+b)-A)^2-(T+A)^2) ≤ 6*A*((B-A)^2-(T+A)^2) := by nlinarith only [hquad, hprod, hcap]
  have hs := (mul_le_mul_iff_right₀ hco).mp hmul
  by_contra! hh
  have hp : 0 < (T+2*(a+b)-A) - (B-A) := by omega
  have hq : 0 < (T+2*(a+b)-A) + (B-A) := by omega
  nlinarith [mul_pos hp hq]

theorem cap_down (A T L B E : ℤ) (ha : 0 ≤ A) (ht : 1 ≤ T) (hl : T ≤ L)
    (h : L^3-L+E ≤ 6*A*((B-A)^2-(L+A)^2)) :
    T^3-T+E ≤ 6*A*((B-A)^2-(T+A)^2) := by
  have h₁ : 0 ≤ L-T := by omega
  have h₂ : 0 ≤ L^2+L*T+T^2-1 := by
    have hlt : 0 ≤ L*T := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg L, sq_nonneg (T-1)]
  have h₃ : 0 ≤ (L+A)+(T+A) := by omega
  nlinarith [mul_nonneg h₁ h₂, mul_nonneg ha (mul_nonneg h₁ h₃)]

theorem cap64 : (116898167 : ℤ)^3-116898167+210768 ≤
    6*65*((64000000000-65)^2-(116898167+65)^2) := by norm_num
theorem cap128 : (185564349 : ℤ)^3-185564349+210768 ≤
    6*65*((128000000000-65)^2-(185564349+65)^2) := by norm_num
theorem cap256 : (294565119 : ℤ)^3-294565119+210768 ≤
    6*65*((256000000000-65)^2-(294565119+65)^2) := by norm_num

end W9061577.HeightToTotal
