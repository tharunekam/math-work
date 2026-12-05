import Mathlib
namespace Fleet661

theorem dot_det_square_identity (a b c d : ℤ) :
    (a*c+b*d)^2 + (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

theorem phase_gap_sum_bound (T u s r k l : ℤ)
    (hs : 1 ≤ k) (hr : 1 ≤ l)
    (hs0 : 0 ≤ s) (hr0 : 0 ≤ r)
    (h1 : T-u = s^2*k) (h2 : T+u = r^2*l) :
    s^2+r^2 ≤ 2*T := by
  have h3 : s^2 ≤ s^2*k := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs)]
  have h4 : r^2 ≤ r^2*l := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]
  linarith

end Fleet661
