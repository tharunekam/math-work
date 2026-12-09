import FiveGenericSmoothCharts
import FiveOddChartBaseChange

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The normalized affine coordinates satisfy their actual sextic
equation at every point of the original curve function field. -/
theorem normalized_function_equation {F : Type*} [Field F]
    (u a r₀ rs lambda b bi η : F) (r D : Fin 5 → F)
    (inverse_beta : b * bi = 1) (square : η ^ 2 = lambda) (scale : lambda ≠ 0)
    (differences : ∀ j, lambda * D j = r j - r₀)
    (factor : sextic u a = (X - C rs) * ∏ j : Fin 5, X - C (r j))
    (U W : F) (original : W ^ 2 = (sextic u a).eval U) :
    (W / (η ^ 5 * b ^ 3)) ^ 2 =
      (affineBranch ((r₀ - rs) * bi) lambda (fun j => D j * bi)).eval
        ((U - r₀) / (lambda * b)) := by
  have hb : b ≠ 0 := by
    intro h
    simp [h] at inverse_beta
  have hη : η ≠ 0 := by
    intro h
    exact scale (by simpa [h] using square.symm)
  have hμ : η ^ 5 * b ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 5 hη) (pow_ne_zero 3 hb)
  have coordinate : r₀ + lambda * b * ((U - r₀) / (lambda * b)) = U := by
    field_simp [scale, hb]
    ring
  have polynomial := normalized_branch_evaluation u a r₀ rs lambda b bi r D
    inverse_beta differences factor ((U - r₀) / (lambda * b))
  rw [coordinate] at polynomial
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 hμ)).mpr
  calc
    W ^ 2 = (sextic u a).eval U := original
    _ = lambda ^ 5 * b ^ 6 *
        (affineBranch ((r₀ - rs) * bi) lambda (fun j => D j * bi)).eval
          ((U - r₀) / (lambda * b)) := polynomial
    _ = _ := by rw [normal_ordinate η lambda b square]; ring

/-- The reciprocal functions satisfy the monic odd equation as an identity
in the actual function field. -/
theorem reciprocal_function_equation {F : Type*} [Field F]
    (lambda : F) (A : Fˣ) (E : Fin 5 → F) (V : Fin 4 → Fˣ)
    (zero_branch : E 0 = 0) (other_branches : ∀ j, E j.succ = V j)
    (x v : F) (nonzero : x ≠ 0)
    (affine : v ^ 2 = (affineBranch (A : F) lambda E).eval x) :
    let L : F := oddScale A V
    (L ^ 2 * v / x ^ 3) ^ 2 = (oddBranch lambda A V).eval (L / x) := by
  let L : F := oddScale A V
  have overlap := binary_chart_overlap (A : F) lambda E x x⁻¹ (inv_mul_cancel₀ nonzero)
  have odd := odd_chart_evaluation lambda A E V zero_branch other_branches x⁻¹
  change (L ^ 2 * v / x ^ 3) ^ 2 = _
  calc
    (L ^ 2 * v / x ^ 3) ^ 2 = L ^ 4 * ((x⁻¹) ^ 6 * v ^ 2) := by
      field_simp [nonzero]
      ring
    _ = L ^ 4 * (infinityBranch (A : F) lambda E).eval x⁻¹ := by
      rw [affine, overlap]
    _ = (oddBranch lambda A V).eval (L * x⁻¹) := odd.symm
    _ = (oddBranch lambda A V).eval (L / x) := by rw [div_eq_mul_inv]

#print axioms normalized_function_equation
#print axioms reciprocal_function_equation
end
end BealCM.FiveFibre.IntegralTower
