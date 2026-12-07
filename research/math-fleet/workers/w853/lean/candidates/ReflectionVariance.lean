import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators

namespace MathFleet.W853

theorem reflected_perturbation_sq {n : ℕ} (rev : Fin n ≃ Fin n)
    (p x e w : Fin n → ℝ) (D c : ℝ)
    (hp : ∀ i, p (rev i) = D - p i)
    (hx : ∀ i, x (rev i) = x i) (he : (∑ i, e i) = 0) :
    2 * (∑ i, p i * x i) = D * (∑ i, x i) ∧
      (∑ i, e i * w i) ^ 2 ≤ (∑ i, e i ^ 2) * (∑ i, (w i - c) ^ 2) := by
  classical
  constructor
  · have h := rev.sum_comp (fun i => p i * x i)
    change (∑ i, p (rev i) * x (rev i)) = ∑ i, p i * x i at h
    simp_rw [hp, hx, sub_mul] at h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
  · have hc : (∑ i, e i * (w i - c)) = ∑ i, e i * w i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he, zero_mul, sub_zero]
    simpa only [hc] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e (fun i => w i - c))

end MathFleet.W853
