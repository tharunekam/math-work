import FiveCurveGenericEvaluation
import FiveFunctionFieldGenerators
import Mathlib.FieldTheory.IntermediateField.Basic

open Polynomial
namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

theorem fraction_abscissa_sub_scalar_ne_zero
    {K : Type*} [Field K] (P : K[X]) [IsDomain (doubleCover P)] (r : K) :
    algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P) -
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P r) ≠ 0 := by
  intro zero
  have relation : xcoord P - scalar P r = 0 := by
    apply IsFractionRing.injective (doubleCover P) (FractionRing (doubleCover P))
    simpa only [map_sub, map_zero] using zero
  have polynomial := congrArg QuadraticAlgebra.re relation
  exact X_sub_C_ne_zero r (by simpa [xcoord, scalar] using polynomial)

/-- A reciprocal change of the two actual coordinates is birational.
Its field isomorphism is constructed from the given curve equation
and proved surjective by recovering both original generators. -/
theorem affine_reciprocal_curve_function_equiv
    {K : Type*} [Field K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (r shift A B : K) (nonzeroA : A ≠ 0) (nonzeroB : B ≠ 0) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    letI : Algebra K F := c.toAlgebra
    let U := g (xcoord P)
    let W := g (ycoord P)
    let X := c shift + c A / (U - c r)
    let Y := c B * W / (U - c r) ^ 3
    Y ^ 2 = aeval X Q →
    Transcendental K X →
    ∃ e : FractionRing (doubleCover Q) ≃+* F,
      (∀ a : K, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
        (scalar Q a)) = c a) ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) = X ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) = Y := by
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := g.comp (scalar P)
  let : Algebra K F := c.toAlgebra
  let U := g (xcoord P)
  let W := g (ycoord P)
  let X := c shift + c A / (U - c r)
  let Y := c B * W / (U - c r) ^ 3
  intro point transcendental
  let M := FractionRing (doubleCover Q)
  let h := algebraMap (doubleCover Q) M
  let φ : M →+* F := curveFunctionMap Q X Y point transcendental
  have constants (a : K) : φ (h (scalar Q a)) = c a := by
    simp only [φ, h, curveFunctionMap_coordinate, curveEvaluation_scalar]
    rfl
  have imageX : φ (h (xcoord Q)) = X := by
    simp only [φ, h, curveFunctionMap_coordinate, curveEvaluation_xcoord]
  have imageY : φ (h (ycoord Q)) = Y := by
    simp only [φ, h, curveFunctionMap_coordinate, curveEvaluation_ycoord]
  have denominator : U - c r ≠ 0 := fraction_abscissa_sub_scalar_ne_zero P r
  have scaleA : c A ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroA
  have scaleB : c B ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroB
  have originalX : U = c r + c A / (X - c shift) := by
    dsimp only [X]
    field_simp [denominator, scaleA]
    ring
  have originalY : W = Y * (U - c r) ^ 3 / c B := by
    dsimp only [Y]
    field_simp [denominator, scaleB]
    ring
  let : Algebra M F := φ.toAlgebra
  let Φ : M →ₐ[M] F := { φ with commutes' := fun _ => rfl }
  let T := Φ.fieldRange
  have constant_mem (a : K) : c a ∈ T := ⟨h (scalar Q a), constants a⟩
  have x_mem : X ∈ T := ⟨h (xcoord Q), imageX⟩
  have y_mem : Y ∈ T := ⟨h (ycoord Q), imageY⟩
  have original_x_mem : U ∈ T := by
    rw [originalX]
    exact T.add_mem (constant_mem r)
      (T.div_mem (constant_mem A) (T.sub_mem x_mem (constant_mem shift)))
  have original_y_mem : W ∈ T := by
    rw [originalY]
    exact T.div_mem
      (T.mul_mem y_mem (T.pow_mem (T.sub_mem original_x_mem (constant_mem r)) 3))
      (constant_mem B)
  have all (a : F) : a ∈ T :=
    curve_function_image_mem P (RingHom.id F) T constant_mem original_x_mem original_y_mem a
  have surjective : Function.Surjective φ := by
    intro a
    exact all a
  let e : M ≃+* F := RingEquiv.ofBijective φ ⟨φ.injective, surjective⟩
  exact ⟨e, constants, imageX, imageY⟩


theorem reciprocal_curve_function_equiv
    {K : Type*} [Field K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (r A B : K) (nonzeroA : A ≠ 0) (nonzeroB : B ≠ 0) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    letI : Algebra K F := c.toAlgebra
    let U := g (xcoord P)
    let W := g (ycoord P)
    let X := c A / (U - c r)
    let Y := c B * W / (U - c r) ^ 3
    Y ^ 2 = aeval X Q →
    Transcendental K X →
    ∃ e : FractionRing (doubleCover Q) ≃+* F,
      (∀ a : K, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
        (scalar Q a)) = c a) ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) = X ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) = Y := by
  simpa only [map_zero, zero_add] using
    affine_reciprocal_curve_function_equiv P Q r 0 A B nonzeroA nonzeroB

#print axioms fraction_abscissa_sub_scalar_ne_zero
#print axioms affine_reciprocal_curve_function_equiv
#print axioms reciprocal_curve_function_equiv

end
end BealCM.RealCorrespondence
