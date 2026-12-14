import Mathlib

namespace FleetHelpers.OccupancyRecursiveOmittedPairGraph

theorem triple_expand (b m q w t g0 g1 g2 g3 : ℝ) :
    (b - (m * (q - 2) - 2 * (w - 3 * t) - 3 * t) - (w - 3 * t) - t) * g0 +
      (m * (q - 2) - 2 * (w - 3 * t) - 3 * t) * g1 +
      (w - 3 * t) * g2 + t * g3 =
    b * g0 + m * (q - 2) * (g1 - g0) +
      w * (g2 - 2 * g1 + g0) + t * (g3 - 3 * g2 + 3 * g1 - g0) := by
  ring

theorem pair_gap (q z m f0 f1 f2 : ℝ) :
    (q * (q - 1) / 2 - m) * f0 -
      (((q - z) * (q - z - 1) / 2 - m) * f0 +
        z * (q - z) * f1 + z * (z - 1) / 2 * f2) =
    z * (q - z) * (f0 - f1) + z * (z - 1) / 2 * (f0 - f2) := by
  ring

theorem matching_strict (P w t W D E : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hw : w ≤ W)
    (ht : 3 * t ≤ w) (hP : W * (3 * D + E) < 3 * P) :
    w * D + t * E < P := by
  have h1 := mul_le_mul_of_nonneg_right hw hD
  have h2 := mul_le_mul_of_nonneg_right (le_trans ht hw) hE
  nlinarith

end FleetHelpers.OccupancyRecursiveOmittedPairGraph
