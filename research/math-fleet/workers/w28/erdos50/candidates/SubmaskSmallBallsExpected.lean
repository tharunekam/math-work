import Mathlib

def W28Expected : Prop :=
  ∀ (K : Set ℝ) (mass : ℝ → ℝ → ℝ) (k : ℕ),
    (∀ b : ℕ, 0 < b → ∃ c : ℝ, 0 < c ∧
      ∀ cutoff : ℝ, ∃ p : ℝ, cutoff < p ∧
        ∀ x ∈ K, c / p ^ k ≤ mass x (2 / p ^ b)) →
    ∀ m : ℕ, 0 < m → ∀ factor radius : ℝ, 0 < factor → 0 < radius →
      ∃ r : ℝ, 0 < r ∧ r < radius ∧
        ∀ x ∈ K, factor * r < (mass x r) ^ m
