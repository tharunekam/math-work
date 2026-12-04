import Mathlib

noncomputable section

open Set Polynomial

namespace WastlundRankFourExtremum

/-- Cleared rank-four numerator on the square board, in normalized coordinates. -/
def squarePolynomial : Polynomial ℝ :=
  C 864 + C (-3048) * X + C 4380 * X ^ 2 + C (-3307) * X ^ 3 +
    C 1404 * X ^ 4 + C (-324) * X ^ 5 + C 32 * X ^ 6

def squareSextic (x : ℝ) : ℝ := squarePolynomial.eval x

theorem squareSextic_eq (x : ℝ) :
    squareSextic x = 864 - 3048 * x + 4380 * x ^ 2 - 3307 * x ^ 3 +
      1404 * x ^ 4 - 324 * x ^ 5 + 32 * x ^ 6 := by
  simp only [squareSextic, squarePolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- In the variable `9/8-x`, the negative derivative has positive coefficients. -/
theorem derivative_expansion (x : ℝ) :
    deriv squareSextic x = -(192 * (9/8 - x)^5 + 540 * (9/8 - x)^4 +
      756 * (9/8 - x)^3 + (4281/8) * (9/8 - x)^2 + (4629/64) * (9/8 - x) +
      2031/1024) := by
  change deriv (fun y : ℝ => squarePolynomial.eval y) x = _
  rw [(squarePolynomial.hasDerivAt x).deriv]
  simp only [squarePolynomial, map_add, derivative_C, derivative_C_mul_X,
    derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
  norm_num
  ring

theorem derivative_negative {x : ℝ} (hx : x ≤ 9/8) : deriv squareSextic x < 0 := by
  have hy : 0 ≤ 9/8 - x := sub_nonneg.mpr hx
  rw [derivative_expansion]
  exact neg_neg_of_pos (by positivity)

theorem square_strictAnti : StrictAntiOn squareSextic (Iic (9/8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · have hc : Continuous squareSextic := continuous_iff_continuousAt.mpr
        (fun x => (squarePolynomial.hasDerivAt x).continuousAt)
    exact hc.continuousOn
  · intro x hx
    have hinc : interior (Iic (9/8 : ℝ)) ⊆ Iic (9/8 : ℝ) := interior_subset
    exact derivative_negative (Set.mem_Iic.mp (hinc hx))

/-- The algebraic obstruction is a unique simple zero in its rational isolating interval. -/
theorem existsUnique_simple_zero :
    ∃! r : ℝ, r ∈ Ioo (43/40 : ℝ) (431/400 : ℝ) ∧ squareSextic r = 0 ∧
      deriv squareSextic r < 0 := by
  have hc : Continuous squareSextic := continuous_iff_continuousAt.mpr
      (fun x => (squarePolynomial.hasDerivAt x).continuousAt)
  have hlo : 0 < squareSextic (43/40) := by norm_num [squareSextic_eq]
  have hhi : squareSextic (431/400) < 0 := by norm_num [squareSextic_eq]
  have hspan : (43/40 : ℝ) ≤ 431/400 := by norm_num
  have htarget : (0 : ℝ) ∈ Ioo (squareSextic (431/400)) (squareSextic (43/40)) :=
    ⟨hhi, hlo⟩
  obtain ⟨r, hr, hz⟩ := intermediate_value_Ioo' hspan hc.continuousOn htarget
  have hu : (431/400 : ℝ) ≤ 9/8 := by norm_num
  have hr' : r ∈ Iic (9/8 : ℝ) := hr.2.le.trans hu
  refine ⟨r, ⟨hr, hz, derivative_negative hr'⟩, ?_⟩
  rintro y ⟨hy, hyz, _⟩
  exact square_strictAnti.injOn (hy.2.le.trans hu) hr' (hyz.trans hz.symm)

end WastlundRankFourExtremum
