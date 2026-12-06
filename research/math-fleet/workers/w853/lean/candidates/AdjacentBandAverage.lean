import OMAStatements.S_oeis_a085807

open scoped BigOperators

/-- Summing the neighboring cofactor comparisons on two successive bands. -/
theorem MathFleet.W853.adjacent_band_average
    (n : ℕ) (a b : ℕ → ℝ)
    (left : ∀ i < n, b i ≤ a i)
    (right : ∀ i < n, b i ≤ a (i + 1)) :
    ((n : ℝ) + 1) * (∑ i ∈ Finset.range n, b i) ≤
      (n : ℝ) * (∑ i ∈ Finset.range (n + 1), a i) := by
  have sumOmittingOne : ∀ m : ℕ, m ≤ n → ∀ j ≤ m,
      (∑ i ∈ Finset.range m, b i) + a j ≤ ∑ i ∈ Finset.range (m + 1), a i := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst j
      simp
    | succ m ih =>
      intro hm j hj
      by_cases h : j ≤ m
      · have old := ih (by omega) j h
        have last := right m (by omega)
        calc
          (∑ i ∈ Finset.range (m + 1), b i) + a j =
              ((∑ i ∈ Finset.range m, b i) + a j) + b m := by
                rw [Finset.sum_range_succ]
                ring
          _ ≤ (∑ i ∈ Finset.range (m + 1), a i) + a (m + 1) :=
            add_le_add old last
          _ = ∑ i ∈ Finset.range (m + 1 + 1), a i := (Finset.sum_range_succ ..).symm
      · have hlast : j = m + 1 := by omega
        subst j
        have pointwise : (∑ i ∈ Finset.range (m + 1), b i) ≤
            ∑ i ∈ Finset.range (m + 1), a i := by
          apply Finset.sum_le_sum
          intro i hi
          exact left i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
        calc
          (∑ i ∈ Finset.range (m + 1), b i) + a (m + 1) ≤
              (∑ i ∈ Finset.range (m + 1), a i) + a (m + 1) :=
                add_le_add_right pointwise _
          _ = ∑ i ∈ Finset.range (m + 1 + 1), a i := (Finset.sum_range_succ ..).symm
  let B : ℝ := ∑ i ∈ Finset.range n, b i
  let A : ℝ := ∑ i ∈ Finset.range (n + 1), a i
  have all : ∀ j ∈ Finset.range (n + 1), B + a j ≤ A := by
    intro j hj
    exact sumOmittingOne n le_rfl j (by have := Finset.mem_range.mp hj; omega)
  have total := Finset.sum_le_sum all
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at total
  change ((n : ℝ) + 1) * B + A ≤ ((n : ℝ) + 1) * A at total
  change ((n : ℝ) + 1) * B ≤ (n : ℝ) * A
  linarith
