import Mathlib

namespace FleetHelpers.RadialGram

/-- The Gram determinant bound, including a zero diagonal, without division. -/
theorem determinant (h c d : ℝ)
    (gram : ∀ x y : ℝ, 0 ≤ h * x ^ 2 + 2 * c * x * y + d * y ^ 2) :
    c ^ 2 ≤ h * d := by
  have hh : 0 ≤ h := by simpa using gram 1 0
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have hz := gram (-(d + 1)) (2 * c)
    rw [← hzero] at hz ⊢
    nlinarith only [hz, sq_nonneg c]
  · have hg := gram c (-h)
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hn)
    nlinarith only [hg, hm]

/-- The two-dimensional residual Gram after projecting away the first direction. -/
theorem projected_quadratic (h u v a b c : ℝ)
    (gram : ∀ t x y : ℝ, 0 ≤ h * t ^ 2 + 2 * t * (u * x + v * y) +
      a * x ^ 2 + 2 * c * x * y + b * y ^ 2) (x y : ℝ) :
    0 ≤ (h * a - u ^ 2) * x ^ 2 + 2 * (h * c - u * v) * x * y +
      (h * b - v ^ 2) * y ^ 2 := by
  have hg : (u * x + v * y) ^ 2 ≤
      h * (a * x ^ 2 + 2 * c * x * y + b * y ^ 2) := by
    apply determinant
    intro t s
    convert gram t (s * x) (s * y) using 1 <;> ring
  nlinarith only [hg]

theorem projected_determinant (h u v a b c : ℝ)
    (gram : ∀ t x y : ℝ, 0 ≤ h * t ^ 2 + 2 * t * (u * x + v * y) +
      a * x ^ 2 + 2 * c * x * y + b * y ^ 2) :
    (h * c - u * v) ^ 2 ≤ (h * a - u ^ 2) * (h * b - v ^ 2) := by
  exact determinant _ _ _ (projected_quadratic h u v a b c gram)

/-- Same-part stationary selected-face charge after the radial subtraction. -/
theorem radial_pair_charge (h y e k f : ℝ)
    (gram : ∀ x z : ℝ, 0 ≤ h * x ^ 2 + 2 * y * x * z + (e - k * f / 3) * z ^ 2) :
    h * k * f + 3 * y ^ 2 ≤ 3 * h * e := by
  have hdet := determinant h y (e - k * f / 3) gram
  nlinarith only [hdet]

theorem stationary_side_gram (t za zb da db ma mb ea eb : ℝ)
    (left : ea = 2 * ma + mb - 6 * (t * zb - db) + 3 * da)
    (right : eb = ma + 2 * mb - 6 * (t * za - da) + 3 * db) :
    3 * ma = 12 * t * zb - 6 * t * za - 9 * db + 2 * ea - eb ∧
    3 * mb = 12 * t * za - 6 * t * zb - 9 * da + 2 * eb - ea := by
  constructor <;> linarith only [left, right]

end FleetHelpers.RadialGram
