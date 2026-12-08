import Mathlib

namespace FleetHelpers.VarianceReserve

theorem reserve_price (D K e η : ℝ) (hK : 0 < K) (hη : η < K) :
    η * D - e ^ 2 / (12 * (K - η)) + e ^ 2 / (12 * K) =
      η * (D - e ^ 2 / (12 * K * (K - η))) := by
  have h : K - η ≠ 0 := ne_of_gt (sub_pos.mpr hη)
  field_simp [ne_of_gt hK, h]
  <;> ring

theorem uniform_square (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem upper_prefix_cap (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) (h : r + d ≤ 1) :
    0 ≤ 1 - r ^ 2 - d ^ 2 := by
  have h1 : 0 ≤ (1 - (r + d)) * (1 + (r + d)) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hr hd]

theorem outgoing_variance (s d D : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hD : d ≤ D) : s * d ^ 2 ≤ s * D ^ 2 := by
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (by linarith : 0 ≤ D + d)]) hs

end FleetHelpers.VarianceReserve
