import Mathlib

def W28Expected : Prop :=
  ∀ (n : ℕ) (p q : ℕ → ℝ), (∀ i, 1 < p i) → (∀ i, 1 < q i) → Monotone p →
    (∀ k ≤ n, (∏ i ∈ Finset.range k, q i) ≤ ∏ i ∈ Finset.range k, p i) →
      (∏ i ∈ Finset.range n, ((q i - 1) / q i)) ≤
        ∏ i ∈ Finset.range n, ((p i - 1) / p i)
