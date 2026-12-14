import Mathlib

namespace FleetHelpers.OccupancyRecursiveDegreeCap

theorem transfer_gain (a b : ℤ) :
    (a - 1) * a + (b + 1) * (b + 2) -
      (a * (a + 1) + b * (b + 1)) = 2 * (b - a + 1) := by
  ring

theorem transfer_strict (a b : ℤ) (hab : a ≤ b) :
    a * (a + 1) + b * (b + 1) <
      (a - 1) * a + (b + 1) * (b + 2) := by
  have h := transfer_gain a b
  linarith

theorem triangle_floor (t W : ℕ) (h : 3 * t ≤ W) :
    t ≤ W / 3 := by
  omega

theorem score_envelope (B L D E m w t W T : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hw : w ≤ W) (ht : t ≤ T) :
    B + m * L + w * D + t * E ≤ B + m * L + W * D + T * E := by
  have h1 := mul_le_mul_of_nonneg_right hw hD
  have h2 := mul_le_mul_of_nonneg_right ht hE
  linarith

end FleetHelpers.OccupancyRecursiveDegreeCap
