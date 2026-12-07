import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic

open scoped BigOperators

/-- Sorted free distances and labels minimize the integer squared displacement.
The fixed part of the energy may be any integer. Equality is characterized even
when the two lists contain ties. -/
theorem MathFleet.W853.minimum_completion_energy
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x g : Fin n → ℤ) (fixed : ℤ)
    (sorted : Monovary x g) :
    fixed + (∑ i, (x i - g i) ^ 2) ≤ fixed + (∑ i, (x i - g (σ i)) ^ 2) ∧
    (fixed + (∑ i, (x i - g i) ^ 2) = fixed + (∑ i, (x i - g (σ i)) ^ 2) ↔
      Monovary x (g ∘ σ)) := by
  classical
  have expand (u : Fin n → ℤ) :
      (∑ i, (x i - u i) ^ 2) =
        (∑ i, x i ^ 2) + (∑ i, u i ^ 2) - 2 * (∑ i, x i * u i) := by
    calc
      _ = ∑ i, (x i ^ 2 + u i ^ 2 - 2 * (x i * u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have invariant : (∑ i, g (σ i) ^ 2) = ∑ i, g i ^ 2 :=
    Equiv.sum_comp σ (fun i => g i ^ 2)
  have hle : (∑ i, x i * g (σ i)) ≤ ∑ i, x i * g i :=
    sorted.sum_mul_comp_perm_le_sum_mul
  have heq : (∑ i, x i * g (σ i)) = (∑ i, x i * g i) ↔ Monovary x (g ∘ σ) :=
    sorted.sum_mul_comp_perm_eq_sum_mul_iff
  rw [expand g, expand (fun i => g (σ i)), invariant]
  constructor
  · omega
  · constructor
    · intro h
      apply heq.mp
      omega
    · intro h
      have := heq.mpr h
      omega
