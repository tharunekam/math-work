import OMAStatements.S_oeis_a085807

open scoped BigOperators

def W853Expected : Prop :=
  ∀ (m : ℕ) (x y : ℕ → ℝ) (B : ℝ),
    (∀ i < m, y i ≤ B * x i ∧ y i ≤ B * x (i + 1) ∧
      x i ≤ B * y i ∧ x (i + 1) ≤ B * y i) →
    (((m : ℝ) + 1) * (∑ i ∈ Finset.range m, y i) ≤
      B * (m : ℝ) * (∑ i ∈ Finset.range (m + 1), x i)) ∧
    ((m : ℝ) * (∑ i ∈ Finset.range (m + 1), x i) ≤
      B * ((m : ℝ) + 1) * (∑ i ∈ Finset.range m, y i))
