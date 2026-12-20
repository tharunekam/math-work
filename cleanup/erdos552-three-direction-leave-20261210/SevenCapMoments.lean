import Mathlib

namespace Erdos552.SevenCapMoments

set_option maxHeartbeats 8000000 in
/-- Integer hyperplane spectrum forced by the seventh-root character norm. -/
theorem spectrum (h d : ℤ) (hnorm : (7*h-114)^2 + 7*d^2 = 1376) :
    h = 11 ∨ h = 13 ∨ h = 16 ∨ h = 20 := by
  have hlo : 11 ≤ h := by
    by_contra! hn
    have hm : 0 ≤ (7*h-114+44)*(7*h-114-44) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith [sq_nonneg d]
  have hhi : h ≤ 21 := by
    by_contra! hn
    have hm : 0 ≤ (7*h-114-40)*(7*h-114+40) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg d]
  have dlo : -14 ≤ d := by
    by_contra! hn
    have hm : 0 ≤ (d+15)*(d-15) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith [sq_nonneg (7*h-114)]
  have dhi : d ≤ 14 := by
    by_contra! hn
    have hm : 0 ≤ (d-15)*(d+15) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (7*h-114)]
  interval_cases h <;> interval_cases d <;> (try norm_num at hnorm) <;> (try norm_num)

/-- The polynomial is nonpositive on the forced spectrum. -/
theorem polynomial_sign (h : ℤ) (hs : h = 11 ∨ h = 13 ∨ h = 16 ∨ h = 20) :
    (h-11)*(h-13)*(h-20) ≤ 0 := by
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num

/-- The four incidence moments contradict nonnegative hyperplane counts. -/
theorem incompatible_counts (a b c d : ℤ) (hc : 0 ≤ c)
    (h0 : a+b+c+d = 19608)
    (h1 : 11*a+13*b+16*c+20*d = 319314)
    (h2 : 55*a+78*b+120*c+190*d = 2576400)
    (h3 : 165*a+286*b+560*c+1140*d = 13706448) : False := by
  linarith

end Erdos552.SevenCapMoments

#print axioms Erdos552.SevenCapMoments.spectrum
#print axioms Erdos552.SevenCapMoments.polynomial_sign
#print axioms Erdos552.SevenCapMoments.incompatible_counts
