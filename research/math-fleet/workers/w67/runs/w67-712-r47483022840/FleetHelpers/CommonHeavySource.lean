import Mathlib

namespace FleetHelpers.CommonHeavySource

theorem exclusive_transfer {p q rx ry : ℝ} (hp : p ≤ 3 * rx / 4)
    (he : q = p - rx + ry) : q + rx / 4 ≤ ry := by linarith

theorem smaller_wall {p rx ry : ℝ} (h : p ≤ 3 * rx / 4) (hp : 0 < p) :
    0 < rx := by linarith

theorem total_outside {a w q rx ry : ℝ} (he : a - w = 1 - ry + q)
    (ht : q + rx / 4 ≤ ry) : a - w ≤ 1 - rx / 4 := by linarith

theorem quadratic_transfer {t p rx ry : ℝ} (ht : 0 ≤ t)
    (he : p + rx / 4 ≤ ry) (h : ry ^ 2 ≤ 2 * t * p) :
    t * rx ≤ 4 * t * ry - 2 * ry ^ 2 := by
  have hm := mul_le_mul_of_nonneg_left he ht
  nlinarith

theorem pair_moment {t x y rx ry : ℝ} (h : t * rx ≤ 4 * t * ry - 2 * ry ^ 2) :
    8 * x ^ 2 * t * rx + 8 * x * y * t * ry ≤ t ^ 2 * (4*x+y)^2 := by
  have hs := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)
  nlinarith only [hs, sq_nonneg (4*x*ry - t*(4*x+y))]

theorem moment_coefficient {x y : ℝ} (hx : 6 / 11 ≤ x) (hX : x ≤ 3 / 5)
    (hy : 0 ≤ y) (hY : y ≤ 1) : (4*x+y)^2 ≤ (583/30)*x := by
  have hp : 0 ≤ x := by linarith
  have ha : 2*x+y ≤ 11/5 := by linarith
  have hz := mul_le_mul_of_nonneg_left ha hp
  have hh := mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ 1+y by linarith)
  nlinarith

theorem mark_moment_bound {x y rx ry t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (h : 8*x^2*t*rx + 8*x*y*t*ry ≤ t^2*(4*x+y)^2)
    (hc : (4*x+y)^2 ≤ (583/30)*x) : x*rx+y*ry ≤ (583/240)*t := by
  have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
  by_contra! hn
  have hp := mul_pos (mul_pos hx ht) (sub_pos.mpr hn)
  nlinarith only [h,hm,hp]

theorem all_moments {t u v z : ℝ} (ht : t ≤ 1/11) (hm : u ≤ (583/240)*t)
    (hv : v ≤ 5/121) (hz : z ≤ u+v) : z < 32/121 := by linarith

theorem residual_ceiling {z r : ℝ} (hz : z < 32/121) (h : r^2 ≤ 2*z) :
    r < 8/11 := by
  by_contra! hn
  have hm := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ r + 8/11 by linarith)
  nlinarith

theorem expensive_predecessor {mass marginal incoming : ℝ} (h : 0 < mass)
    (hcost : (6/11)*mass ≤ marginal) (hprice : marginal ≤ 3*incoming/4)
    (hsmall : incoming < (8/11)*mass) : False := by linarith

theorem second_source_weight {a w ry : ℝ} (ha : 101/90 < a) (hr : ry < 1/4)
    (h : a-w ≤ 1+(3/8)*ry) : 41/1440 < w := by linarith

end FleetHelpers.CommonHeavySource
