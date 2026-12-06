import OMAStatements.S_oeis_a085807
import Mathlib.Data.Real.Basic

open scoped BigOperators
open OMA.S_oeis_a085807

namespace MathFleet.W853

private theorem scaled_sum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (r i * (M i (σ i) : ℝ) * c (σ i))) =
      ((∏ i, r i) * ∏ j, c j) * (matrixPerm M : ℝ) := by
  classical
  let φ : ℤ →+* ℝ := Int.castRingHom ℝ
  have cast_perm : (matrixPerm M : ℝ) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M i (σ i) : ℝ) := by
    change φ (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, φ (M i (σ i))
    simp only [map_sum, map_prod]
  rw [cast_perm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ c]
  ring

/-- A common positive two-sided diagonal scaling preserves the exact registered
integer permanent comparison. This permits analytic bounds on scaled matrices. -/
theorem scaled_toeplitz_comparison :
    ∀ (n : ℕ) (f : ℕ → ℕ) (r c : Fin n → ℝ), (∀ i, 0 < r i) → (∀ i, 0 < c i) →
      ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (r i * (toeplitzMatrix n id i (σ i) : ℝ) * c (σ i))) ≤
       (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (r i * (toeplitzMatrix n f i (σ i) : ℝ) * c (σ i))) ↔
       a n ≤ matrixPerm (toeplitzMatrix n f)) := by
  intro n f r c hr hc
  classical
  rw [scaled_sum, scaled_sum]
  have hscale : 0 < (∏ i, r i) * ∏ j, c j :=
    mul_pos (Finset.prod_pos (fun i _ => hr i)) (Finset.prod_pos (fun j _ => hc j))
  rw [mul_le_mul_iff_right₀ hscale]
  change ((a n : ℤ) : ℝ) ≤ ((matrixPerm (toeplitzMatrix n f) : ℤ) : ℝ) ↔ _
  exact Int.cast_le

end MathFleet.W853
