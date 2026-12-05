import Mathlib

open scoped BigOperators

def W28Expected : Prop :=
  ∀ (coordinates selected : Finset ℕ), selected ⊆ coordinates →
    (∀ p ∈ coordinates, 2 ≤ p) → ∀ intensity : ℝ, 0 < intensity →
      (∏ p ∈ coordinates, if p ∈ selected then intensity / ((p : ℝ) - 1 + intensity)
        else 1 - intensity / ((p : ℝ) - 1 + intensity)) *
      (∏ p ∈ coordinates, (1 + (intensity - 1) / (p : ℝ))) =
      intensity ^ selected.card *
      (∏ p ∈ coordinates, if p ∈ selected then 1 / (p : ℝ) else 1 - 1 / (p : ℝ))
