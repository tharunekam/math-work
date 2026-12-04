import Mathlib

namespace W34ModularAlgebra

/-- An explicit algebraic envelope for the finite smoothing inequality.
The hypotheses retain the analytic premise; this does not assert that premise. -/
theorem quadratic_smoothing_envelope
    {c e y : ℝ} (hc : 1 / 2 ≤ c) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hy : 0 ≤ y)
    (h : c * y ^ 2 ≤ (1 + 3 * e / 2) * (2 + 4 * e * y / 3)) :
    y ^ 2 ≤ 2 / c + 60 * e := by
  have hc0 : 0 < c := by linarith
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hfactor : 0 ≤ 2 + 4 * e * y / 3 := by positivity
  have hlinear : y ^ 2 ≤ 10 + 20 * y / 3 := by
    have h₁ : (1 / 2 : ℝ) * y ^ 2 ≤ c * y ^ 2 :=
      mul_le_mul_of_nonneg_right hc hy2
    have h₂ : (1 + 3 * e / 2) * (2 + 4 * e * y / 3) ≤
        (5 / 2 : ℝ) * (2 + 4 * e * y / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) hfactor
    have hey : e * y ≤ y := by
      nlinarith [mul_le_mul_of_nonneg_right he1 hy]
    nlinarith
  have hy8 : y ≤ 8 := by
    by_contra hbad
    have hgt : 8 < y := lt_of_not_ge hbad
    have hmul : 8 * y < y ^ 2 := by
      nlinarith [sq_nonneg (y - 8)]
    nlinarith
  have he2 : e ^ 2 ≤ e := by
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1)]
  have hprod : e * y ≤ 8 * e := by
    nlinarith [mul_le_mul_of_nonneg_left hy8 he0]
  have hprod2 : e ^ 2 * y ≤ 8 * e := by
    have h₁ : e ^ 2 * y ≤ 8 * e ^ 2 :=
      by
        nlinarith [mul_le_mul_of_nonneg_left hy8 (sq_nonneg e)]
    nlinarith
  have hupper : c * y ^ 2 ≤ 2 + (89 / 3 : ℝ) * e := by
    nlinarith
  have h60 : (89 / 3 : ℝ) * e ≤ c * (60 * e) := by
    have hce := mul_le_mul_of_nonneg_right hc he0
    nlinarith
  calc
    y ^ 2 ≤ (2 + c * (60 * e)) / c :=
      (le_div_iff₀ hc0).mpr (by nlinarith)
    _ = 2 / c + 60 * e := by
      rw [add_div, mul_div_cancel_left₀ (60 * e) (ne_of_gt hc0)]

end W34ModularAlgebra
