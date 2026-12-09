import FiveCurveCoefficientAction
import FiveRealCorrespondenceField
import FiveCurveFunctionExt

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
open BealCM.FiveFibre.InertiaSupport
noncomputable section

variable {K : Type*} [Field K]

theorem coefficient_function_coordinates
    (P : K[X]) [IsDomain (doubleCover P)] (σ : coefficientStabilizer P) :
    let j := algebraMap (doubleCover P) (FractionRing (doubleCover P))
    coefficientFunctionFieldAction P σ (j (xcoord P)) = j (xcoord P) ∧
    coefficientFunctionFieldAction P σ (j (ycoord P)) = j (ycoord P) ∧
    ∀ c : K, coefficientFunctionFieldAction P σ (j (scalar P c)) =
      j (scalar P (σ.val c)) := by
  obtain ⟨abscissa, ordinate, constants⟩ := coefficient_curve_coordinates P σ
  refine ⟨?_, ?_, ?_⟩
  · rw [coefficient_function_field_integral]
    exact congrArg (algebraMap (doubleCover P) (FractionRing (doubleCover P))) abscissa
  · rw [coefficient_function_field_integral]
    exact congrArg (algebraMap (doubleCover P) (FractionRing (doubleCover P))) ordinate
  · intro c
    rw [coefficient_function_field_integral]
    exact congrArg (algebraMap (doubleCover P) (FractionRing (doubleCover P))) (constants c)

theorem function_correspondence_coefficient_fixed [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_root : σ.val r = r) :
    (functionCorrespondencePolynomial P A r).map
      (coefficientFunctionFieldAction P σ).toRingHom =
        functionCorrespondencePolynomial P A r := by
  obtain ⟨abscissa, ordinate, constants⟩ := coefficient_function_coordinates P σ
  simp [functionCorrespondencePolynomial, abscissa, ordinate, constants,
    fixed_parameter, fixed_root, map_ofNat]

/-- The actual coefficient automorphism lifts to the quadratic
correspondence component and fixes its adjoined abscissa. -/
def correspondenceCoefficientEquiv [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_root : σ.val r = r) :
    AdjoinRoot (functionCorrespondencePolynomial P A r) ≃+*
      AdjoinRoot (functionCorrespondencePolynomial P A r) :=
  AdjoinRoot.mapRingEquiv (coefficientFunctionFieldAction P σ)
    (functionCorrespondencePolynomial P A r) (functionCorrespondencePolynomial P A r)
    (by
      rw [function_correspondence_coefficient_fixed P A r σ fixed_parameter fixed_root]
      exact Associated.refl _)

theorem correspondence_coefficient_first_projection [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_root : σ.val r = r) (x : FractionRing (doubleCover P)) :
    correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
      (algebraMap (FractionRing (doubleCover P))
        (AdjoinRoot (functionCorrespondencePolynomial P A r)) x) =
    algebraMap (FractionRing (doubleCover P))
      (AdjoinRoot (functionCorrespondencePolynomial P A r))
        (coefficientFunctionFieldAction P σ x) := by
  simp [correspondenceCoefficientEquiv, AdjoinRoot.algebraMap_eq]

theorem correspondence_coefficient_root [CharZero K]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    (σ : coefficientStabilizer P) (fixed_parameter : σ.val A = A)
    (fixed_root : σ.val r = r) :
    correspondenceCoefficientEquiv P A r σ fixed_parameter fixed_root
      (AdjoinRoot.root (functionCorrespondencePolynomial P A r)) =
        AdjoinRoot.root (functionCorrespondencePolynomial P A r) := by
  simp [correspondenceCoefficientEquiv]

#print axioms coefficient_function_coordinates
#print axioms function_correspondence_coefficient_fixed
#print axioms correspondence_coefficient_first_projection
#print axioms correspondence_coefficient_root

end
end BealCM.RealCorrespondence
