import Mathlib

/-- Independent proposition guarded for the actual totient cross product. -/
def W28Expected : Prop :=
  ∀ (x : ℝ) (m₁ m₂ d₁ d₂ n r : ℕ), 0 < x →
    Nat.totient m₁ = n * d₁ → Nat.totient m₂ = r * n * d₂ →
    0 ≤ (r : ℝ) * (d₂ : ℝ) * ((Nat.totient m₁ : ℝ) - x * (m₁ : ℝ)) →
    0 ≤ (d₁ : ℝ) * ((Nat.totient m₂ : ℝ) - x * (m₂ : ℝ)) →
    (r : ℝ) * (d₂ : ℝ) * ((Nat.totient m₁ : ℝ) - x * (m₁ : ℝ)) < x →
    (d₁ : ℝ) * ((Nat.totient m₂ : ℝ) - x * (m₂ : ℝ)) < x →
    Nat.totient m₁ * m₂ = Nat.totient m₂ * m₁
