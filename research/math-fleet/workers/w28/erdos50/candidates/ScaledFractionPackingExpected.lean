import Mathlib

def W28Expected : Prop :=
  ∀ (M D N : ℕ) (a b : ℕ → ℕ), 0 < M →
    (∀ i ≤ N, 0 < b i ∧ b i ≤ D ∧ M ∣ a i) →
    (∀ i < N, a i * b (i + 1) < a (i + 1) * b i) →
    (N : ℝ) * M ≤ ((a N : ℝ) / b N - (a 0 : ℝ) / b 0) * (D : ℝ) ^ 2
