import Mathlib

namespace FleetHelpers.VarianceDistance

theorem source_square (a c p : ℝ) (hc : 0 < c) :
    p * (a - c * p) / 2 =
      a ^ 2 / (8 * c) - (c / 2) * (p - a / (2 * c)) ^ 2 := by
  field_simp [ne_of_gt hc] <;> ring

theorem floor_center (p m q : ℝ) (hp : m ≤ p) (hq : q ≤ m) :
    (m - q) ^ 2 + (p - m) ^ 2 ≤ (p - q) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

theorem endpoint_upper (g p l : ℝ) (hg : g ≤ 0) (hl : l ≤ p) :
    g * p ≤ g * l :=
  mul_le_mul_of_nonpos_left hl hg

theorem projected_square (b u n z : ℝ) (hb : 0 ≤ b) (hu : b ≤ u)
    (hc : u ^ 2 ≤ n * z) : b ^ 2 ≤ n * z := by
  have hs : 0 ≤ u + b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hs]

end FleetHelpers.VarianceDistance
