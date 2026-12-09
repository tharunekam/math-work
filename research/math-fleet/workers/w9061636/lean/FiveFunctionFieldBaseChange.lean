import FiveDoubleCoverBaseChange
import FiveCurveCoefficientAction
import FiveDoubleCoverEmbedding

open Polynomial
open scoped nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower InertiaSupport

/-- The actual function-field embedding induced by a quadratic
coefficient extension. -/
def curveFunctionBaseChange {k K : Type*} [Field k] [Field K]
    (f : k →+* K) (P : k[X]) (Q : K[X]) (polynomial : P.map f = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)] :
    FractionRing (doubleCover P) →+* FractionRing (doubleCover Q) :=
  IsFractionRing.lift
    (g := (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))).comp
      (doubleCoverMap f P Q polynomial))
    ((IsFractionRing.injective (doubleCover Q) (FractionRing (doubleCover Q))).comp
      (double_cover_map_injective f f.injective P Q polynomial))

theorem curve_function_basechange_integral {k K : Type*} [Field k] [Field K]
    (f : k →+* K) (P : k[X]) (Q : K[X]) (polynomial : P.map f = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)] (z : doubleCover P) :
    curveFunctionBaseChange f P Q polynomial
      (algebraMap (doubleCover P) (FractionRing (doubleCover P)) z) =
    algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
      (doubleCoverMap f P Q polynomial z) := by
  rw [curveFunctionBaseChange, IsFractionRing.lift_algebraMap]

theorem curve_function_basechange_coordinates {k K : Type*} [Field k] [Field K]
    (f : k →+* K) (P : k[X]) (Q : K[X]) (polynomial : P.map f = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)] :
    let ψ := curveFunctionBaseChange f P Q polynomial
    let g := algebraMap (doubleCover P) (FractionRing (doubleCover P))
    let h := algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
    ψ (g (xcoord P)) = h (xcoord Q) ∧
    ψ (g (ycoord P)) = h (ycoord Q) ∧
    ∀ a : k, ψ (curveConstants (F := FractionRing (doubleCover P)) P a) =
      curveConstants (F := FractionRing (doubleCover Q)) Q (f a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [curve_function_basechange_integral]
    apply congrArg (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)))
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, xcoord]
  · rw [curve_function_basechange_integral]
    apply congrArg (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)))
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, ycoord]
  · intro a
    change curveFunctionBaseChange f P Q polynomial
      (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a)) = _
    rw [curve_function_basechange_integral]
    apply congrArg (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)))
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, scalar]

/-- Compatible coefficient automorphisms commute with the actual
quadratic function-field embedding. -/
theorem curve_function_basechange_action {k K : Type*} [Field k] [Field K]
    (f : k →+* K) (P : k[X]) (Q : K[X]) (polynomial : P.map f = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (σ : coefficientStabilizer P) (τ : coefficientStabilizer Q)
    (compatible : ∀ a : k, τ.val (f a) = f (σ.val a)) :
    (curveFunctionBaseChange f P Q polynomial).comp
        (coefficientFunctionFieldAction P σ).toRingHom =
      (coefficientFunctionFieldAction Q τ).toRingHom.comp
        (curveFunctionBaseChange f P Q polynomial) := by
  apply IsLocalization.ringHom_ext ((doubleCover P)⁰)
  apply RingHom.ext
  intro z
  change curveFunctionBaseChange f P Q polynomial
      (coefficientFunctionFieldAction P σ
        (algebraMap (doubleCover P) (FractionRing (doubleCover P)) z)) =
    coefficientFunctionFieldAction Q τ
      (curveFunctionBaseChange f P Q polynomial
        (algebraMap (doubleCover P) (FractionRing (doubleCover P)) z))
  rw [coefficient_function_field_integral, curve_function_basechange_integral,
    curve_function_basechange_integral, coefficient_function_field_integral]
  apply congrArg (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)))
  apply QuadraticAlgebra.ext <;> ext n <;>
    simp [coefficientCurveAction, coefficientCurveEquiv, doubleCoverMap, compatible]

#print axioms curveFunctionBaseChange
#print axioms curve_function_basechange_integral
#print axioms curve_function_basechange_coordinates
#print axioms curve_function_basechange_action

end
end BealCM.FiveFibre.GeometricOdd
