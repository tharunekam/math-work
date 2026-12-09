import FiveFixedInfinityModel

open Polynomial

namespace BealCM.FiveFibre.IntegralTower

noncomputable section

theorem mapped_fixed_infinity_equation
    {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (lambda : R) (A : Rˣ)
    (E : Fin 5 → R) (W : Fin 5 → Rˣ)
    (values : ∀ j, (W j : R) = (A : R) + lambda * E j)
    (t v : F) (denominator : f (A : R) + f lambda * t ≠ 0)
    (point : v ^ 2 =
      (affineBranch (f (A : R)) (f lambda) (fun j => f (E j))).eval t) :
    let D := f (fixedInfinityScale W : R)
    (D ^ 2 * f (A : R) ^ 5 * v / (f (A : R) + f lambda * t) ^ 3) ^ 2 =
      ((fixedInfinityBranch A E W).map f).eval
        (D * f (A : R) * t / (f (A : R) + f lambda * t)) := by
  let D := f (fixedInfinityScale W : R)
  have mapped_values (j : Fin 5) :
      f (W j : R) = f (A : R) + f lambda * f (E j) := by
    rw [values, map_add, map_mul]
  have factors (j : Fin 5) : f (A : R) + f lambda * f (E j) ≠ 0 := by
    rw [← mapped_values]
    exact ((W j).isUnit.map f).ne_zero
  have scale : D = ∏ j : Fin 5, (f (A : R) + f lambda * f (E j)) := by
    change f (fixedInfinityScale W : R) = _
    simp only [fixedInfinityScale, Units.val_prod, map_prod]
    exact Finset.prod_congr rfl (fun j _ => mapped_values j)
  have roots (j : Fin 5) :
      f (fixedInfinityRoots A E W j) =
        D * f (A : R) * f (E j) / (f (A : R) + f lambda * f (E j)) := by
    have inverse : f (↑(W j)⁻¹ : R) = (f (W j : R))⁻¹ := by
      change (↑(Units.map f (W j))⁻¹ : F) = _
      rw [Units.val_inv_eq_inv_val]
      rfl
    simp only [fixedInfinityRoots, map_mul, inverse, mapped_values, div_eq_mul_inv]
    rfl
  have original : v ^ 2 =
      (f (A : R) + f lambda * t) * ∏ j : Fin 5, (t - f (E j)) := by
    simpa only [affineBranch, eval_mul, eval_add, eval_prod, eval_sub, eval_C,
      eval_X] using point
  have equation := fixed_infinity_field_equation
    (f (A : R)) (f lambda) (fun j => f (E j)) factors t v denominator original
  change (D ^ 2 * f (A : R) ^ 5 * v / (f (A : R) + f lambda * t) ^ 3) ^ 2 = _
  simp only [fixedInfinityBranch, map_prod, Polynomial.map_sub, map_X, map_C,
    eval_prod, eval_sub, eval_X, eval_C]
  simp_rw [roots]
  rw [scale]
  exact equation

#print axioms mapped_fixed_infinity_equation

end
end BealCM.FiveFibre.IntegralTower
