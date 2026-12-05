import Mathlib

namespace MO121687Supplement

open scoped BigOperators

/-- A specialization that distinguishes two values of a coordinate detects a
positive-degree monomial in that coordinate. With nonnegative coefficients,
its contribution is strictly increasing throughout the positive orthant. -/
theorem strict_of_separates {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (j : Fin n)
    (hnonneg : ∀ d, 0 ≤ p.coeff d)
    {s t : Fin n → ℝ} (hoff : ∀ i, i ≠ j → s i = t i)
    (hsep : p.eval₂ (algebraMap ℚ ℝ) s ≠ p.eval₂ (algebraMap ℚ ℝ) t)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hxy : ∀ i, i ≠ j → x i = y i) (hj : x j < y j) :
    p.eval₂ (algebraMap ℚ ℝ) x < p.eval₂ (algebraMap ℚ ℝ) y := by
  classical
  obtain ⟨d, hd, hdj⟩ : ∃ d ∈ p.support, d j ≠ 0 := by
    by_contra h
    apply hsep
    simp only [MvPolynomial.eval₂_eq']
    apply Finset.sum_congr rfl
    intro m hm
    apply congrArg (fun z : ℝ => (algebraMap ℚ ℝ) (p.coeff m) * z)
    apply Finset.prod_congr rfl
    intro i _
    by_cases hij : i = j
    · subst i
      have hz : m j = 0 := by
        by_contra hne
        exact h ⟨m, hm, hne⟩
      simp [hz]
    · rw [hoff i hij]
  have hle (i : Fin n) : x i ≤ y i := by
    by_cases hij : i = j
    · simpa [hij] using hj.le
    · exact (hxy i hij).le
  have hpowers (m : Fin n →₀ ℕ) (i : Fin n) : x i ^ m i ≤ y i ^ m i :=
    pow_le_pow_left₀ (hx i).le (hle i) _
  simp only [MvPolynomial.eval₂_eq']
  apply Finset.sum_lt_sum
  · intro m _
    apply mul_le_mul_of_nonneg_left
    · exact Finset.prod_le_prod (fun i _ => pow_nonneg (hx i).le _) (fun i _ => hpowers m i)
    · change 0 ≤ ((p.coeff m : ℚ) : ℝ)
      exact_mod_cast hnonneg m
  · refine ⟨d, hd, ?_⟩
    apply mul_lt_mul_of_pos_left
    · exact Finset.prod_lt_prod (fun i _ => pow_pos (hx i) _) (fun i _ => hpowers d i)
        ⟨j, Finset.mem_univ j, pow_lt_pow_left₀ hj (hx j).le hdj⟩
    · have hc : 0 < p.coeff d :=
        lt_of_le_of_ne (hnonneg d) (MvPolynomial.mem_support_iff.mp hd).symm
      change 0 < ((p.coeff d : ℚ) : ℝ)
      exact_mod_cast hc

end MO121687Supplement
