import Mathlib

namespace FleetHelpers.LatticePrefix

theorem tail_price_mono {J k r d : ℝ} (hr : 0 < r) (hd : r ≤ d)
    (harea : J ≤ k * (r - k)) :
    (J + k * (r - r + k)) / r ≤ (J + k * (d - r + k)) / d := by
  apply (div_le_div_iff₀ hr (hr.trans_le hd)).2
  have hgap := mul_nonneg (sub_nonneg.mpr harea) (sub_nonneg.mpr hd)
  nlinarith only [hgap]

theorem tail_deficit_zero {d r w : ℝ} (hw : 0 ≤ w) (hd : r ≤ d)
    (hr : 1 ≤ r * w) : max (1 - d * w) 0 = 0 := by
  exact max_eq_right (sub_nonpos.mpr (hr.trans (mul_le_mul_of_nonneg_right hd hw)))

theorem later_budgets {q w V r y : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hr : 1 ≤ r * w) (hV : r ≤ V) (hy : y ≤ q * (r * w)) :
    y ≤ 3 * max (1 - V * w) 0 ^ 2 + q * (V * w) := by
  rw [tail_deficit_zero hw hV hr]
  simpa using hy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hV hw) hq)

theorem pair_credit {wu wv w du dv gain : ℝ} (hw : 0 ≤ w)
    (hu : w ≤ wu) (hv : w ≤ wv) (hdu : 0 ≤ du) (hdv : 0 ≤ dv)
    (hgain : gain ≤ du + dv) : w * gain ≤ wu * du + wv * dv := by
  calc
    w * gain ≤ w * (du + dv) := mul_le_mul_of_nonneg_left hgain hw
    _ = w * du + w * dv := by ring
    _ ≤ wu * du + wv * dv := add_le_add
      (mul_le_mul_of_nonneg_right hu hdu) (mul_le_mul_of_nonneg_right hv hdv)

end FleetHelpers.LatticePrefix
