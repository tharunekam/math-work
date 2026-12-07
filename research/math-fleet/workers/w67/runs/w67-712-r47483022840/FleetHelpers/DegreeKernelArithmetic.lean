import Mathlib

namespace FleetHelpers.DegreeKernelArithmetic

theorem quartic_tangent (k y : ℝ) :
    4 * y ^ 3 * k - 3 * y ^ 4 ≤ k ^ 4 := by
  have h : 0 ≤ (k - y) ^ 2 * ((k + y) ^ 2 + 2 * y ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by positivity))
  nlinarith [h]

theorem fourth_cost_dual (h a k y : ℝ) (hh : 0 ≤ h) :
    -3 * h * y ^ 4 - 2 * (y ^ 3 + a) ^ 2 ≤
      h * (k ^ 4 + 2 * h * k ^ 2 + 4 * a * k) := by
  calc
    -3 * h * y ^ 4 - 2 * (y ^ 3 + a) ^ 2 ≤
        h * (2 * h * k ^ 2 + 4 * (y ^ 3 + a) * k - 3 * y ^ 4) := by
          nlinarith [sq_nonneg (h * k + (y ^ 3 + a))]
    _ ≤ h * (k ^ 4 + 2 * h * k ^ 2 + 4 * a * k) := by
      apply mul_le_mul_of_nonneg_left _ hh
      nlinarith [quartic_tangent k y]

theorem correction_bracket (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    1 ≤ 4 - 3 * s - 2 * s ^ 2 * (1 - s) := by
  have hsq : s ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h₁ h₀
    nlinarith
  have h := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr h₁)
  nlinarith

theorem stationary_residual_cap (r z : ℝ) (hr : r ^ 2 ≤ 2 * z)
    (hz : z ≤ 1 / 3) :
    r ≤ min (5 / 6) (3 / 8 + 4 * z / 3) := by
  apply le_min
  · nlinarith [sq_nonneg (r - 5 / 6)]
  · nlinarith [sq_nonneg (r - 3 / 4)]

end FleetHelpers.DegreeKernelArithmetic
