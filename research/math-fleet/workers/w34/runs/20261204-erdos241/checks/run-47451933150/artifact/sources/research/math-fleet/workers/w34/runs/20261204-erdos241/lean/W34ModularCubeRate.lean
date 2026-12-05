import Mathlib

/-! # Scalar estimates for smoothing modular additive energy -/

namespace W34ModularCubeRate

theorem square_budget {E D K b a : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hcap : E ≤ b + 2*a*D) (hD : D^2 ≤ E*K) :
    E ≤ (Real.sqrt (b+a^2*K) + a*Real.sqrt K)^2 := by
  have hprod : (Real.sqrt E * Real.sqrt K)^2 = E*K := by
    rw [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hK]
  have hds : D ≤ Real.sqrt E * Real.sqrt K := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h)
      (show 0 < D + Real.sqrt E * Real.sqrt K by
        have hnn := mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg K)
        linarith)
    nlinarith
  have hscaled : (a*Real.sqrt K)^2 = a^2*K := by rw [mul_pow, Real.sq_sqrt hK]
  have hquad : (Real.sqrt E - a*Real.sqrt K)^2 ≤ b+a^2*K := by
    nlinarith [mul_le_mul_of_nonneg_left hds ha, Real.sq_sqrt hE]
  have harg : 0 ≤ b+a^2*K := by positivity
  have hs : Real.sqrt E - a*Real.sqrt K ≤ Real.sqrt (b+a^2*K) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < (Real.sqrt E - a*Real.sqrt K) + Real.sqrt (b+a^2*K) by
        linarith [Real.sqrt_nonneg (b+a^2*K)])
    nlinarith [Real.sq_sqrt harg]
  have hupper : Real.sqrt E ≤ Real.sqrt (b+a^2*K) + a*Real.sqrt K := by linarith
  have hsum : 0 ≤ (Real.sqrt (b+a^2*K) + a*Real.sqrt K) + Real.sqrt E := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hupper) hsum, Real.sq_sqrt hE]

theorem quadratic_supersolution {u Y : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hY : Y^2 ≤ 1+(7/6:ℝ)*u*Y) : Y ≤ 1 + (3/4:ℝ)*u := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (show 0 < Y+(1+(3/4:ℝ)*u)-(7/6:ℝ)*u by linarith)
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]

theorem modular_error {c u X Y : ℝ} (hc : (1/2:ℝ) ≤ c)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hY0 : 0 ≤ Y)
    (hY : Y^2 ≤ 1+(7/6:ℝ)*u*Y)
    (hX : c*X ≤ 2*(1+(3/2:ℝ)*u)*Y^2) :
    X ≤ 2/c + 27*u := by
  have h := quadratic_supersolution hu hu1 hY
  have hsum : 0 ≤ (1+(3/4:ℝ)*u)+Y := by positivity
  have hsq : Y^2 ≤ (1+(3/4:ℝ)*u)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hsum]
  have hprod := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2*(1+(3/2:ℝ)*u) by positivity)
  have hpos : 0 < c := by linarith
  have hfinal : X*c ≤ 2 + 27*u*c := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1),
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1),
      mul_nonneg hu (sub_nonneg.mpr hc)]
  calc
    X ≤ (2+27*u*c)/c := (le_div_iff₀ hpos).mpr hfinal
    _ = 2/c+27*u := by field_simp; ring

end W34ModularCubeRate
