import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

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
