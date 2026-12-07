import Mathlib

namespace MathFleet.W28.PuncturedTangents

open scoped BigOperators

/-- The height saving at the dimension-one-third endpoint and the reciprocal
difference that supplies the second term of the moving cusp. -/
theorem prefix_height_and_reciprocal_difference :
    (∀ (B J : ℝ) (j : ℕ),
      3 * (B * ((j : ℝ) + 1 + J) * 4 ^ (j + 1) -
        3 * ∑ i ∈ Finset.range j, B * ((i : ℝ) + 1 + J) * 4 ^ (i + 1)) =
      B * (4 ^ (j + 2) + 12 * J - 4)) ∧
    (∀ (L b d : ℝ), L - b ≠ 0 → L - d ≠ 0 →
      1 / (L - b) - 1 / (L - d) = (b - d) / ((L - b) * (L - d))) := by
  constructor
  · intro B J j
    induction j with
    | zero => simp <;> ring
    | succ j ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ, pow_succ] at ih ⊢
      linear_combination ih
  · intro L b d hb hd
    field_simp [hb, hd] <;> ring

end MathFleet.W28.PuncturedTangents
