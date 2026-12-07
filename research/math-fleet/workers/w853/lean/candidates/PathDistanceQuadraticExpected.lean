import Mathlib

def W853Expected : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), (∑ i, x i) = 0 →
    (∑ i, ∑ j, x i * x j * |(i.val : ℝ) - j.val|) =
      -2 * ∑ k ∈ Finset.range n, (∑ i, x i * (if k < i.val then 1 else 0))^2
