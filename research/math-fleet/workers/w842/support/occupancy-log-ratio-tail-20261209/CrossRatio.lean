import Mathlib

/-! Candidate algebraic kernel for the integral comparison; not kernel-checked.
The full logarithm/integral argument is in README.md. -/
namespace Erickson.OccupancyLogRatio

theorem cross_ratio_mul (x y a s : ℝ) (hxy : x ≤ y) (hsa : s ≤ a) :
    (x + s) * (y + a) ≤ (x + a) * (y + s) := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hsa)
  nlinarith only [h]

theorem cross_ratio_strict (x y a s : ℝ) (hxy : x < y) (hsa : s < a) :
    (x + s) * (y + a) < (x + a) * (y + s) := by
  have h := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hsa)
  nlinarith only [h]

end Erickson.OccupancyLogRatio
