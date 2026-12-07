import OMAStatements.S_oeis_a085807
import Mathlib.Tactic

open scoped BigOperators

/-- Integer row and column potentials certify the least possible score below a
displacement budget, including score and displacement from already fixed bands. -/
theorem MathFleet.W853.assignment_energy_dual {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (cost energy : Fin n → Fin n → ℤ)
    (u v : Fin n → ℤ) (fixedCost fixedEnergy cap μ : ℤ)
    (hμ : 0 ≤ μ)
    (hcap : fixedEnergy + (∑ i, energy i (σ i)) ≤ cap)
    (edges : ∀ i j, u i + v j ≤ cost i j + μ * energy i j) :
    fixedCost + (∑ i, u i) + (∑ j, v j) + μ * (fixedEnergy - cap) ≤
      fixedCost + (∑ i, cost i (σ i)) := by
  classical
  have hsum : (∑ i, (u i + v (σ i))) ≤ ∑ i, (cost i (σ i) + μ * energy i (σ i)) :=
    Finset.sum_le_sum (fun i _ => edges i (σ i))
  have permuted : (∑ i, v (σ i)) = ∑ i, v i := Equiv.sum_comp σ v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, permuted, ← Finset.mul_sum] at hsum
  have permitted := mul_le_mul_of_nonneg_left hcap hμ
  rw [mul_add] at permitted
  rw [mul_sub]
  linarith
