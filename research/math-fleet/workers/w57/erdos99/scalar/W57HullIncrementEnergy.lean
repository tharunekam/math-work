import Mathlib

namespace W57.HullIncrementEnergy

/-- Algebraic conversion of a nonnegative count excess to a square budget. -/
theorem square_excess (m K s budget : ℝ)
    (hm : 3*K ≤ m) (hcount : m ≤ 3*K+s) (hsq : s^2 ≤ budget) :
    (m-3*K)^2 ≤ budget := by
  have hx : 0 ≤ m-3*K := sub_nonneg.mpr hm
  have hxs : m-3*K ≤ s := by linarith
  have hs : 0 ≤ s := le_trans hx hxs
  have hmul := mul_le_mul hxs hxs hx hs
  nlinarith

/-- Conversion of the aggregate squared error estimate to the count bound. -/
theorem count_of_square (m K s budget : ℝ)
    (hs : 0 ≤ s) (hb : 0 ≤ budget)
    (hcount : m ≤ 3*K+s) (hsq : s^2 ≤ budget) :
    m ≤ 3*K+Real.sqrt budget := by
  have hroot : s ≤ Real.sqrt budget := by
    by_contra! h
    have hdiff : 0 < s-Real.sqrt budget := by linarith
    have hsum : 0 < s+Real.sqrt budget := by linarith [Real.sqrt_nonneg budget]
    nlinarith [mul_pos hdiff hsum, Real.sq_sqrt hb]
  linarith

/-- Explicit boundary energy consequence with L=16 and pi < 22/7.
The geometric path counting and layer-cake inputs are not formalized here. -/
theorem energy_threshold (D R B E m : ℝ)
    (hR : 1 ≤ R) (hD : 28000*R ≤ D)
    (hB : B ≤ D/4) (hE : 0 ≤ E) (hm : 0 ≤ m)
    (hcount : D ≤ B+4+(22/7)*D/16+2*E+3*(1156*R)+m)
    (hsq : m^2 ≤ (88/7)*1156*D*(R*E)) :
    D/1000000 < R*E := by
  have hDpos : 0 < D := by linarith
  by_contra! hsmall
  have hEE : E ≤ R*E := by
    simpa using (mul_le_mul_of_nonneg_right hR hE)
  have hcoef : 0 ≤ (88/7 : ℝ)*1156*D := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsmall hcoef
  have hmsmall : m < D/8 := by
    by_contra! hlarge
    have hpos : 0 < m+D/8 := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hlarge) (le_of_lt hpos)
    have hDsq : 0 < D^2 := by positivity
    nlinarith
  linarith

#print axioms square_excess
#print axioms count_of_square
#print axioms energy_threshold

end W57.HullIncrementEnergy
