import Mathlib

namespace FleetHelpers.ActiveDoubletons

theorem pair_products (x y z k : ℝ) (hx : x ≤ 1) (hy : y ≤ x)
    (hz : z ≤ x) (hk0 : 0 ≤ k) (hk : 4*k ≤ 1)
    (hxy : x*y ≤ k) (hxz : x*z ≤ k) : x+y+z ≤ 1+2*k := by
  by_cases h : x ≤ 2*k
  · linarith
  · have hxpos : 0 < x := by linarith
    have hab := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (show 0 ≤ x-2*k by linarith)
    by_contra hf
    have hbad := mul_pos hxpos (show 0 < x+y+z-(1+2*k) by linarith)
    nlinarith

theorem selected_pair (ab ac bc : ℝ) (hac : 0 ≤ ac) (hbc : 0 ≤ bc)
    (h : 0 < ab-ac-bc) : 0 < ab := by linarith

theorem centre_budget (x y m i z r : ℝ) (hm : x*y ≤ m)
    (hs : 8*m = 6*i-3*r^2) (hi : i ≤ z) : 4*x*y ≤ 3*z := by
  nlinarith [sq_nonneg r]

theorem side_cap (a s x y : ℝ) (hs : 2*a-3+y ≤ s)
    (hm : s ≤ 1+(3/2)*x) (hbal : x ≤ 2*y) (hz : 3*x < 1) :
    a < 13/6 := by linarith

end FleetHelpers.ActiveDoubletons
