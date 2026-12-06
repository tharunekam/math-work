import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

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
                add_le_add pointwise (le_refl _)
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

theorem MathFleet.W853.rearrangement_with_error
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x u h : Fin n → ℝ) (c E : ℝ)
    (hxu : Monovary x u)
    (herr : ∀ i, |h i - (c * x i + u i)| ≤ E) :
    c / 2 * (∑ i, (x i - x (σ i)) ^ 2) - E * (∑ i, |x i - x (σ i)|) ≤
      ∑ i, (x i - x (σ i)) * h i := by
  classical
  let d : Fin n → ℝ := fun i => x i - x (σ i)
  change c / 2 * (∑ i, (d i) ^ 2) - E * (∑ i, |d i|) ≤ ∑ i, d i * h i
  have hsq : (∑ i, (x (σ i)) ^ 2) = ∑ i, (x i) ^ 2 :=
    Equiv.sum_comp σ (fun i => (x i) ^ 2)
  have hquad : (∑ i, (d i) ^ 2) = 2 * ∑ i, d i * x i := by
    calc
      _ = ∑ i, (2 * (d i * x i) + ((x (σ i)) ^ 2 - (x i) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
        ring
  have horder : 0 ≤ ∑ i, d i * u i := by
    have ho : (∑ i, x (σ i) * u i) ≤ ∑ i, x i * u i :=
      hxu.sum_comp_perm_mul_le_sum_mul
    simpa only [d, sub_mul, Finset.sum_sub_distrib, sub_nonneg] using ho
  have hlow : -(E * ∑ i, |d i|) ≤ ∑ i, d i * (h i - (c * x i + u i)) := by
    calc
      _ = ∑ i, -(|d i| * E) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm E]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply (abs_le.mp ?_).1
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)
  have htotal : (∑ i, d i * h i) =
      (c * ∑ i, d i * x i) + (∑ i, d i * u i) +
        ∑ i, d i * (h i - (c * x i + u i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hquad, htotal]
  nlinarith

/-- The cancellation of the finite permutation sum gives a quadratic
bound for a Lipschitz error in the band gradient. -/
theorem MathFleet.W853.lipschitz_band_cancellation
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x q : Fin n → ℝ) (K : ℝ)
    (h : ∀ i j, |q i - q j| ≤ K * |x i - x j|) :
    |∑ i, (x (σ i) - x i) * q i| ≤ (K / 2) * ∑ i, (x (σ i) - x i) ^ 2 := by
  classical
  let d : Fin n → ℝ := fun i => x (σ i) - x i
  change |∑ i, d i * q i| ≤ K / 2 * ∑ i, (d i) ^ 2
  have squares : (∑ i, (x (σ i)) ^ 2) = ∑ i, (x i) ^ 2 :=
    Equiv.sum_comp σ (fun i => (x i) ^ 2)
  have quadratic : (∑ i, (d i) ^ 2) = -(2 * ∑ i, d i * x i) := by
    calc
      _ = ∑ i, (((x (σ i)) ^ 2 - (x i) ^ 2) - 2 * (d i * x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, squares]
        ring
  have upper (v : Fin n → ℝ) (hv : ∀ i j, |v i - v j| ≤ K * |x i - x j|) :
      (∑ i, d i * v i) ≤ K / 2 * ∑ i, (d i) ^ 2 := by
    have mono : Monovary (fun i => K * x i + v i) x := by
      intro i j hij
      have hij' := hv i j
      rw [abs_of_nonpos (sub_nonpos.mpr hij.le)] at hij'
      have he := (abs_le.mp hij').2
      dsimp
      nlinarith only [he]
    have order : (∑ i, x (σ i) * (K * x i + v i)) ≤
        ∑ i, x i * (K * x i + v i) :=
      mono.symm.sum_comp_perm_mul_le_sum_mul
    have zero : (∑ i, d i * (K * x i + v i)) ≤ 0 := by
      simpa only [d, sub_mul, Finset.sum_sub_distrib, sub_nonpos] using order
    have combine : (∑ i, d i * (K * x i + v i)) =
        K * (∑ i, d i * x i) + ∑ i, d i * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [combine] at zero
    rw [quadratic]
    nlinarith only [zero]
  have lower := upper (fun i => -q i) (by
    intro i j
    simpa only [neg_sub_neg, abs_sub_comm (q j) (q i)] using h i j)
  simp only [mul_neg, Finset.sum_neg_distrib] at lower
  exact abs_le.mpr ⟨by linarith only [lower], upper q h⟩

theorem MathFleet.W853.checked_band_estimates :
    (∀ (k : ℕ) (u v : ℕ → ℝ), (∀ j < k, v j ≤ u j) → (∀ j < k, v j ≤ u (j + 1)) →
    ((k : ℝ) + 1) * (∑ j ∈ Finset.range k, v j) ≤
      (k : ℝ) * (∑ j ∈ Finset.range (k + 1), u j)) ∧
    (∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (rank envelope score : Fin n → ℝ) (slope tolerance : ℝ),
    Monovary rank envelope →
    (∀ k, |score k - (slope * rank k + envelope k)| ≤ tolerance) →
    slope / 2 * (∑ k, (rank k - rank (p k))^2) - tolerance * (∑ k, |rank k - rank (p k)|)
      ≤ ∑ k, (rank k - rank (p k)) * score k) ∧
    (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x q : Fin n → ℝ) (K : ℝ),
    (∀ i j, |q i - q j| ≤ K * |x i - x j|) →
    |∑ i, (x (σ i) - x i) * q i| ≤ K / 2 * ∑ i, (x (σ i) - x i) ^ 2) :=
  ⟨@MathFleet.W853.adjacent_band_average, @MathFleet.W853.rearrangement_with_error, @MathFleet.W853.lipschitz_band_cancellation⟩
