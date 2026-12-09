import Mathlib

namespace Fleet661

/-- Binary coarsening of a pair of probability histograms. -/
theorem affine_histogram_binary_bound (x y : ℝ)
    (hx : 1/2 ≤ x) (hy : y ≤ 1/2) :
    x*y+(1-x)*(1-y) ≤ 1/2 := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [h]

/-- A diagonal agreement bounded by a binary coarsening forces the common mode. -/
theorem affine_histogram_common_mode (x y E : ℝ)
    (hx : 1/2 < x) (hE : 1/2 < E)
    (h : E ≤ x*y+(1-x)*(1-y)) : 1/2 < y := by
  by_contra hy
  have hb := affine_histogram_binary_bound x y hx.le (le_of_not_gt hy)
  linarith only [h, hE, hb]

/-- Rearranged algebraic packing bound for a high-mass affine cell. -/
theorem affine_histogram_packing (m r : ℝ)
    (hr : 0 ≤ r) (hm : 0 ≤ m)
    (h : m^2 ≤ (1+2*r)^2) : m ≤ 1+2*r := by
  by_contra hn
  have ht : 1+2*r < m := lt_of_not_ge hn
  have hp : 0 < m+(1+2*r) := by linarith
  have hmul := mul_pos (sub_pos.mpr ht) hp
  nlinarith only [hmul, h]

end Fleet661
