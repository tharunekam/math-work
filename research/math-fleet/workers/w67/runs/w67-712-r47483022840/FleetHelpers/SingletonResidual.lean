import Mathlib

namespace FleetHelpers.SingletonResidual

theorem residual_cap (x y si sj c d e : ℝ) (hc : c ≤ 1-x)
    (hd : d ≤ 1-y) (he : e ≤ si+sj+c+d) :
    e ≤ 2-x-y+si+sj := by linarith

theorem two_unmarked (x y : ℝ) (hxy : x ≤ y)
    (hh : 8*x ≤ 3*(2-x-y)) : x ≤ 3/7 := by linarith

theorem one_unmarked (x y : ℝ) (hxy : x ≤ y)
    (hh : 8*x ≤ 3*(2-y)) : x ≤ 6/11 := by linarith

theorem count_discount (r g q : ℝ) (hr : 1 < r) (hq : q < 1/2)
    (hh : (r-1)*(1-q) ≤ 2*g) : (r-1)/4 < g := by
  have h := mul_pos (show 0 < r-1 by linarith) (show 0 < 1/2-q by linarith)
  nlinarith

theorem row_threshold (k t : ℝ)
    (h : 2*(k-1)*t ≤ 3*k*(1-t)) : (5*k-2)*t ≤ 3*k := by
  nlinarith

end FleetHelpers.SingletonResidual
