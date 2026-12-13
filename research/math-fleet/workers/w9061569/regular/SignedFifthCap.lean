import Mathlib

namespace Erdos552

/-- The codegree second moment of an induced C4-free graph bounds its
ordered edge count. A square upper bound for the support suffices. -/
theorem signed_fifth_induced_cap (t M a : ℝ)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hta : t ≤ a^2) (hm : M^2 ≤ t*(t^2+M)) :
    M ≤ t*(a+1) := by
  by_contra! h
  have hMt : t < M := by nlinarith [mul_nonneg ht ha]
  have hMa : t*a < M-t := by nlinarith only [h]
  have h1 : t^2 ≤ t*a^2 := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hta)]
  have h2 : t^3 ≤ (t*a)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hta)]
  have h3 : 0 < (M-t-t*a)*(M+t*a) := by
    apply mul_pos (by linarith only [hMa])
    nlinarith [mul_nonneg ht ha]
  nlinarith only [hm,h2,h3,mul_nonneg (sq_nonneg t) ha]

/-- A convenient rational cap on the good supports. -/
theorem signed_fifth_good_cap (x t M : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (htx : t ≤ 3*x^2/5) (hm : M^2 ≤ t*(t^2+M)) :
    M ≤ 12*x^3/25+3*x^2/5 := by
  have ha : 0 ≤ 4*x/5 := by positivity
  have hta : t ≤ (4*x/5)^2 := by nlinarith [sq_nonneg x]
  have h := signed_fifth_induced_cap t M (4*x/5) ht hM ha hta hm
  have hb := mul_nonneg (sub_nonneg.mpr htx) (show 0 ≤ 4*x/5+1 by positivity)
  nlinarith only [h,hb]

/-- A uniform cap on the exceptional supports. -/
theorem signed_fifth_bad_cap (x t M : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (htx : t ≤ 3*x^2) (hm : M^2 ≤ t*(t^2+M)) :
    M ≤ 6*x^3+3*x^2 := by
  have ha : 0 ≤ 2*x := by positivity
  have hta : t ≤ (2*x)^2 := by nlinarith [sq_nonneg x]
  have h := signed_fifth_induced_cap t M (2*x) ht hM ha hta hm
  have hb := mul_nonneg (sub_nonneg.mpr htx) (show 0 ≤ 2*x+1 by positivity)
  nlinarith only [h,hb]

/-- Exact expansion of the signed-distance energy. -/
theorem signed_fifth_shift_energy (z d : ℝ) :
    (z^2+z-(d-1))^2 =
      (z^2-d)^2+2*(z^2-d)*(z+1)+(z+1)^2 := by ring

/-- Principal centering identity, with squared overlap w. -/
theorem signed_fifth_center (l p N w : ℝ) :
    l*p^2-2*N*w*l*p+N^2*w*l =
      l*(p-N)^2+(1-w)*l*(2*N*p-N^2) := by ring

/-- A fixed margin between the local and spectral limiting constants. -/
theorem signed_fifth_strict_margin (x : ℝ) (hx : 0 < x) :
    12*x^3/25 < x^3/2 := by
  have h : 0 < x^3 := pow_pos hx 3
  linarith

end Erdos552

#print axioms Erdos552.signed_fifth_induced_cap
#print axioms Erdos552.signed_fifth_good_cap
#print axioms Erdos552.signed_fifth_bad_cap
#print axioms Erdos552.signed_fifth_shift_energy
#print axioms Erdos552.signed_fifth_center
#print axioms Erdos552.signed_fifth_strict_margin
