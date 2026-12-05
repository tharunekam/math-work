import Mathlib

/-- Quantitative separation of the actual totient ratio, in terms of distinct prime count. -/
def W28Expected : Prop :=
  ∀ {n a b : ℕ}, 0 < n → 0 < a → 0 < b → a.Coprime b → ¬ Squarefree b →
    ((a : ℝ) / b) / ((((a + 1) ^ (2 ^ n.primeFactors.card) : ℕ) : ℝ) - 1) ≤
      |(n.totient : ℝ) / n - (a : ℝ) / b|
