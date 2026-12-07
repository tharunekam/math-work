import Mathlib

namespace MathFleet.W853

/-- Twice the change in a linearly decreasing band multiplicity equals its squared
displacement after a permutation of the labels. -/
theorem permuted_band_displacement (n : ℕ) (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (width : ℝ) :
    (∑ i : Fin n, 2 * (width - a i) * (a (p i) - a i)) =
      ∑ i : Fin n, (a (p i) - a i) ^ 2 := by
  classical
  have h₁ : (∑ i : Fin n, a (p i)) = ∑ i : Fin n, a i := p.sum_comp a
  have h₂ : (∑ i : Fin n, (a (p i)) ^ 2) = ∑ i : Fin n, (a i) ^ 2 :=
    p.sum_comp (fun i => (a i) ^ 2)
  have hterm (i : Fin n) :
      2 * (width - a i) * (a (p i) - a i) - (a (p i) - a i) ^ 2 =
        (2 * width) * (a (p i) - a i) - ((a (p i)) ^ 2 - (a i) ^ 2) := by
    ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂, sub_self, mul_zero]

end MathFleet.W853
