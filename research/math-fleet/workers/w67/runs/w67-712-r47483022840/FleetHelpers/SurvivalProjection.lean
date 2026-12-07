import Mathlib

namespace FleetHelpers.SurvivalProjection

/-- Cells from zero to `h` carrying their integrated square, mass and doubled first moment. -/
inductive Cells : ℝ → ℝ → ℝ → ℝ → Prop where
  | zero : Cells 0 0 0 0
  | add {a b p t e : ℝ} (f : ℝ) (previous : Cells a p t e) (ordered : a ≤ b) :
      Cells b (p + (b - a) * f ^ 2) (t + (b - a) * f) (e + (b ^ 2 - a ^ 2) * f)

theorem cell_quadratic (a b f x y z : ℝ) (hab : a ≤ b) :
    0 ≤ (b - a) * f ^ 2 * x ^ 2 - 2 * (b - a) * f * x * y -
      (b ^ 2 - a ^ 2) * f * x * z + (b - a) * y ^ 2 +
      (b ^ 2 - a ^ 2) * y * z + (b ^ 3 - a ^ 3) * z ^ 2 / 3 := by
  have hs : 0 ≤ b - a := sub_nonneg.mpr hab
  calc
    0 ≤ (b - a) * (f * x - y - (a + b) * z / 2) ^ 2 + (b - a) ^ 3 * z ^ 2 / 12 := by
      positivity
    _ = _ := by ring

theorem Cells.quadratic {h p t e : ℝ} (cells : Cells h p t e) : ∀ x y z : ℝ,
    0 ≤ p * x ^ 2 - 2 * t * x * y - e * x * z +
      h * y ^ 2 + h ^ 2 * y * z + h ^ 3 * z ^ 2 / 3 := by
  induction cells with
  | zero => intro x y z; norm_num
  | @add a b p t e f previous ordered ih =>
    intro x y z
    have first := ih x y z
    have last := cell_quadratic a b f x y z ordered
    nlinarith only [first, last]

theorem moment_projection (h p t e : ℝ) (hh : 0 < h)
    (gram : ∀ x y z : ℝ, 0 ≤ p * x ^ 2 - 2 * t * x * y - e * x * z +
      h * y ^ 2 + h ^ 2 * y * z + h ^ 3 * z ^ 2 / 3) :
    h ^ 2 * t ^ 2 + 3 * (h * t - e) ^ 2 ≤ h ^ 3 * p := by
  have tested := gram (h ^ 3) (h * (4 * h * t - 3 * e)) (6 * (e - h * t))
  have collected : 0 ≤ h ^ 3 * (h ^ 3 * p - (h ^ 2 * t ^ 2 + 3 * (h * t - e) ^ 2)) := by
    nlinarith only [tested]
  by_contra! hc
  have hneg := mul_neg_of_pos_of_neg (pow_pos hh 3) (sub_neg.mpr hc)
  exact (not_lt_of_ge collected) hneg

theorem Cells.projection {h p t e : ℝ} (cells : Cells h p t e) (hh : 0 < h) :
    h ^ 2 * t ^ 2 + 3 * (h * t - e) ^ 2 ≤ h ^ 3 * p :=
  moment_projection h p t e hh cells.quadratic

theorem shared_residual_prices (a b u v z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ≤ z) (hv : v ≤ z) : u * a + v * b ≤ z * (a + b) := by
  nlinarith only [mul_le_mul_of_nonneg_right hu ha, mul_le_mul_of_nonneg_right hv hb]

end FleetHelpers.SurvivalProjection
