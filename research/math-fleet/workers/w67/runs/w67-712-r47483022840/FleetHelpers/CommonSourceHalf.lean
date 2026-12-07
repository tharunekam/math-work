import Mathlib

namespace FleetHelpers.CommonSourceHalf

theorem residual_sum {t rx ry : ℝ} (ht : 0 < t)
    (hh : t*rx ≤ 4*t*ry-2*ry^2) : ry+3*rx/4 ≤ 8*t/3 := by
  by_contra! hn
  have hp := mul_pos ht (sub_pos.mpr hn)
  nlinarith only [hh,hp,sq_nonneg (4*t-3*ry)]

theorem common_receivers {t rx ry xgroup k : ℝ} (ht : t < 1/6)
    (h0 : k = 1-ry-xgroup) (hx : xgroup ≤ 3*rx/4)
    (hr : ry+3*rx/4 ≤ 8*t/3) : 5/9 < k := by linarith

theorem low_price_failure {m k z : ℝ} (hm : 11/24 < m) (hk : 5/9 < k)
    (hp : (4/3)*m*k ≤ z) (hz : z ≤ 1/3) : False := by
  have hi := mul_pos (sub_pos.mpr hm) (show 0 < k by linarith)
  nlinarith only [hi,hk,hp,hz]

theorem completed_square (r : ℝ) : 3*r-5*r^2 ≤ 9/20 := by
  nlinarith only [sq_nonneg (10*r-3)]

theorem row_two_ceiling {x c s : ℝ} (hx : x ≤ 6/11) (hc : c ≤ 1/2)
    (hs : s ≤ 9/20) : x+c+s < 27/16 := by linarith

end FleetHelpers.CommonSourceHalf
