import Mathlib

namespace W9061577.Height

/-- The second-largest magnitude must exceed 7937/10000 of the largest one. -/
theorem pair_sum_cap (B A : ℤ) (hB : 1000000 ≤ B) (hA : 0 ≤ A)
    (h : B^3 - B ≤ 2 * (A^3 - A) + 210768) :
    10000 * (B - A) ≤ 2063 * B := by
  have hb : 0 ≤ B := by omega
  by_contra! bad
  have hratio : 10000 * A ≤ 7937 * B := by omega
  have hcube : (10000 * A)^3 ≤ (7937 * B)^3 := by gcongr
  have hbig : 1000000000000 * B ≤ B^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B * (B+1000000) by positivity)]
  nlinarith only [hcube,h,hA,hB,hbig]

/-- A Bernstein-basis certificate on the whole interval [0,769/100]. -/
private theorem window_polynomial (s x : ℤ) (hx : 0 ≤ x)
    (h : 100*x ≤ 769*s) :
    4*x^3 ≤ 24*s*(x+s)^2 + 7*s^3 := by
  have hu : 0 ≤ 769*s-100*x := by omega
  have hv : 0 ≤ 100*x := by positivity
  have cert : 0 ≤ 31000000*(769*s-100*x)^3
       + 462120000*(769*s-100*x)^2*(100*x)
       + 2250506400*(769*s-100*x)*(100*x)^2
       + 359964*(100*x)^3 := by positivity
  nlinarith only [cert]

/-- The window used by the height search cannot discard a solution. -/
theorem lower_window (N s x r : ℤ) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hr : x+s ≤ r) (hcut : 4*N+8*s < s^3)
    (heq : 2*s*(s^2-1)+6*s*r^2 ≤ x^3-x+N) :
    769*s < 100*x := by
  by_contra! hz
  have hpoly := window_polynomial s x hx hz
  have hsq : (x+s)^2 ≤ r^2 := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hsq hs
  nlinarith only [hpoly,hmul,heq,hcut,hx]

end W9061577.Height
