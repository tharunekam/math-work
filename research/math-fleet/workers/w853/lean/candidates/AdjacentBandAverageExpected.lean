import OMAStatements.S_oeis_a085807

open scoped BigOperators

def W853Expected : Prop :=
  ∀ (k : ℕ) (u v : ℕ → ℝ), (∀ j < k, v j ≤ u j) → (∀ j < k, v j ≤ u (j + 1)) →
    ((k : ℝ) + 1) * (∑ j ∈ Finset.range k, v j) ≤
      (k : ℝ) * (∑ j ∈ Finset.range (k + 1), u j)
