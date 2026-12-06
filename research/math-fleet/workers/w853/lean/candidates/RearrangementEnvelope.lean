import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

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
