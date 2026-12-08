import Mathlib

namespace Fleet661

-- Research-only algebraic interfaces for the quotient disk saturation proof.
theorem quotient_disk_radius_slack (a b R S z t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : b ≤ R) (hS : a ≤ S)
    (h₁ : t ≤ a * (R - b)) (h₂ : z - t ≤ b * (S - a)) :
    z ≤ a * R + b * S - 2 * a * b := by
  nlinarith

theorem quotient_disk_equal_radius (a R : ℝ)
    (ha : 0 ≤ a) (hR : 2 * a ≤ R) :
    a * R ≤ 2 * a * R - 2 * a ^ 2 := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hR)]

theorem quotient_disk_mismatch_scale (M e R n C : ℝ)
    (hM : M ≤ e) (hC : 0 ≤ C)
    (hn : n ≤ C * M * R ^ 2) :
    n ≤ C * e * R ^ 2 := by
  exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC) (sq_nonneg R))

end Fleet661
