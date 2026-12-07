import Mathlib

namespace FleetHelpers.TwoLabelMaximum

theorem singleton_load (a load r m wall : ℝ) (ha : 0 < a)
    (hc : a*load ≤ m) (hs : 8*m = 6*a*r-3*wall^2) :
    4*load ≤ 3*r := by
  by_contra hn
  have h := mul_pos ha (show 0 < 4*load-3*r by linarith)
  nlinarith [sq_nonneg wall]

theorem two_weights (x y : ℝ) (hm : 27/16 < x+y)
    (hy : y ≤ 1) (hh : 8*x ≤ 3*(1+y)) :
    11/16 < x ∧ 21/22 < y := by constructor <;> linarith

theorem small_owner (a x y c : ℝ) (hx : 11/16 < x) (hy : y ≤ 1)
    (hp : 8*x ≤ 3*(x+y+c)) (hc : 4*a ≤ 3*(1-x-c)) :
    a < 1/8 := by linarith

theorem tiny_incoming (a r : ℝ) (_ha : 0 ≤ a) (ha' : a < 1/8)
    (hr : 0 ≤ r) (hr' : r < 1/22) : a*r < 1/176 := by
  have h := mul_le_mul_of_nonneg_right ha'.le hr
  linarith

theorem heavy_marginal (i m r : ℝ) (hi : i < 1/176)
    (hm : 0 ≤ m) (hs : 8*m = 6*i - 3*r^2) :
    m < 3/704 ∧ r^2 < 1/88 := by constructor <;> nlinarith [sq_nonneg r]

end FleetHelpers.TwoLabelMaximum
