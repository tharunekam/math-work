import Mathlib

open scoped BigOperators

def W28Expected : Prop :=
    (∀ (B J : ℝ) (j : ℕ),
      3 * (B * ((j : ℝ) + 1 + J) * 4 ^ (j + 1) -
        3 * ∑ i ∈ Finset.range j, B * ((i : ℝ) + 1 + J) * 4 ^ (i + 1)) =
      B * (4 ^ (j + 2) + 12 * J - 4)) ∧
    (∀ (L b d : ℝ), L - b ≠ 0 → L - d ≠ 0 →
      1 / (L - b) - 1 / (L - d) = (b - d) / ((L - b) * (L - d)))
