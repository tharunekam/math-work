import Mathlib

open scoped BigOperators

def W28Expected : Prop :=
  ∀ (D x : ℕ), (¬ 4 ∣ D) → ∀ (s : Finset ℕ) (c : ℕ → ℝ) (K : ℝ),
    0 < K → (∀ i ∈ s, 0 ≤ c i) →
    (4 * x ≠ 3 * D) ∧
      (∏ i ∈ s, min (c i) K) * (∏ i ∈ s, (1 + c i / K)) ≤
        (2 : ℝ) ^ s.card * ∏ i ∈ s, c i
