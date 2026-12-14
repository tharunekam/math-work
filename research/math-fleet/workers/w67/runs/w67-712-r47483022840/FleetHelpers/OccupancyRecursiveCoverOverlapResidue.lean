import Mathlib

namespace FleetHelpers.OccupancyRecursiveCoverOverlapResidue

/-- Small positive local excess: its uncapped quadratic is below the affine bound. -/
theorem small_cap (r x : ℚ) (hx : 1 ≤ x) (hxr : x ≤ r) :
    x * (x - 1) ≤ r * (x - 1) := by
  exact mul_le_mul_of_nonneg_right hxr (sub_nonneg.mpr hx)

/-- Large local excess: the crude degree cap lies below the same affine bound. -/
theorem large_cap (r x : ℚ) (hxr : r ≤ x) :
    (r - 1) * x ≤ r * (x - 1) := by
  nlinarith only [hxr]

/-- The local residue-sum inequality specializes to Q ≤ 10 for a 25-block cover. -/
theorem nine_cover (D Q : ℕ) (hD : D = 16)
    (h : 6 * Q + 180 ≤ 15 * D) : Q ≤ 10 := by
  omega

/-- Pair-count bound after the local residue improvement. -/
theorem nine_pair (D Q P : ℕ) (hD : D = 16)
    (h : 6 * Q + 180 ≤ 15 * D) (hP : P = D + Q) : P ≤ 26 := by
  omega

end FleetHelpers.OccupancyRecursiveCoverOverlapResidue
