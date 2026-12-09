import FiveReciprocalFunctionEquiv

open Polynomial
namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The exact scaled and pointed coordinates used by the registered
odd model give the same actual function-field isomorphism. -/
theorem pointed_reciprocal_curve_equiv
    {K : Type*} [Field K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (r a d l : K) (nonzeroA : a ≠ 0) (nonzeroD : d ≠ 0) (nonzeroL : l ≠ 0) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    letI : Algebra K F := c.toAlgebra
    let x := (g (xcoord P) - c r) / c a
    let v := g (ycoord P) / c d
    let X := c l / x
    let Y := c l ^ 2 * v / x ^ 3
    Y ^ 2 = aeval X Q →
    Transcendental K X →
    ∃ e : FractionRing (doubleCover Q) ≃+* F,
      (∀ b : K, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
        (scalar Q b)) = c b) ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) = X ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) = Y := by
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := g.comp (scalar P)
  let : Algebra K F := c.toAlgebra
  let U := g (xcoord P)
  let W := g (ycoord P)
  let x := (U - c r) / c a
  let v := W / c d
  let X := c l / x
  let Y := c l ^ 2 * v / x ^ 3
  intro point transcendental
  let A := l * a
  let B := l ^ 2 * a ^ 3 / d
  have scaleA : c a ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroA
  have scaleD : c d ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroD
  have denominator : U - c r ≠ 0 := fraction_abscissa_sub_scalar_ne_zero P r
  have formulaX : X = c A / (U - c r) := by
    dsimp only [X, x, A]
    rw [map_mul]
    field_simp [scaleA, denominator]
  have formulaY : Y = c B * W / (U - c r) ^ 3 := by
    dsimp only [Y, v, x, B]
    rw [map_div₀, map_mul, map_pow, map_pow]
    field_simp [scaleA, scaleD, denominator]
    ring
  have nonzeroBigA : A ≠ 0 := mul_ne_zero nonzeroL nonzeroA
  have nonzeroBigB : B ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 nonzeroL) (pow_ne_zero 3 nonzeroA)) nonzeroD
  obtain ⟨e, constants, abscissa, ordinate⟩ :=
    reciprocal_curve_function_equiv P Q r A B nonzeroBigA nonzeroBigB
      (by rw [← formulaX, ← formulaY]; exact point)
      (by rw [← formulaX]; exact transcendental)
  exact ⟨e, constants, abscissa.trans formulaX.symm, ordinate.trans formulaY.symm⟩

#print axioms pointed_reciprocal_curve_equiv

end
end BealCM.RealCorrespondence
