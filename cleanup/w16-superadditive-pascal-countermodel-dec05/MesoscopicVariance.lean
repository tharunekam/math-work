import Mathlib

namespace Erdos77Mesoscopic

theorem scaled_variance (n : ℕ) (a : Fin n → ℝ) :
    (∑ i, ((n : ℝ) * a i - ∑ j, a j)^2) =
      (n : ℝ)^2 * (∑ i, (a i)^2) - (n : ℝ) * (∑ i, a i)^2 := by
  classical
  let D : ℝ := ∑ i, a i
  change (∑ i, ((n : ℝ) * a i - D)^2) =
      (n : ℝ)^2 * (∑ i, (a i)^2) - (n : ℝ) * D^2
  calc
    _ = ∑ i : Fin n, ((n : ℝ)^2 * (a i)^2 -
        (2 * (n : ℝ) * D) * a i + D^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change (n : ℝ)^2 * (∑ i, (a i)^2) -
        (2 * (n : ℝ) * D) * D + (n : ℝ) * D^2 = _
      ring

theorem scaled_budget (n : ℕ) (a : Fin n → ℝ) (B : ℝ)
    (h : (∑ i, (a i)^2) ≤ B) :
    (∑ i, ((n : ℝ) * a i - ∑ j, a j)^2) ≤
      (n : ℝ)^2 * B - (n : ℝ) * (∑ i, a i)^2 := by
  rw [scaled_variance]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) _

#print axioms scaled_variance
#print axioms scaled_budget

end Erdos77Mesoscopic
