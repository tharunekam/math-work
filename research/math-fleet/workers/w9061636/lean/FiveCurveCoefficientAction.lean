import FiveDoubleCoverBase
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial
namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

variable {R : Type*} [CommRing R]

/-- Coefficient automorphisms preserving the actual branch polynomial. -/
def coefficientStabilizer (P : R[X]) : Subgroup (R ≃+* R) where
  carrier := {σ | P.map σ.toRingHom = P}
  one_mem' := by ext n; simp
  mul_mem' := by
    intro σ τ hσ hτ
    ext n
    have hs := congrArg (fun Q : R[X] => Q.coeff n) hσ
    have ht := congrArg (fun Q : R[X] => Q.coeff n) hτ
    simp only [coeff_map] at hs ht ⊢
    change σ (P.coeff n) = P.coeff n at hs
    change τ (P.coeff n) = P.coeff n at ht
    change σ (τ (P.coeff n)) = P.coeff n
    rw [ht, hs]
  inv_mem' := by
    intro σ hσ
    ext n
    have hs := congrArg (fun Q : R[X] => Q.coeff n) hσ
    simp only [coeff_map] at hs ⊢
    change σ (P.coeff n) = P.coeff n at hs
    change σ.symm (P.coeff n) = P.coeff n
    simpa only [σ.symm_apply_apply] using (congrArg σ.symm hs).symm

def coefficientCurveEquiv (P : R[X]) (σ : coefficientStabilizer P) :
    IntegralTower.doubleCover P ≃+* IntegralTower.doubleCover P where
  toFun := IntegralTower.doubleCoverMap σ.val.toRingHom P P σ.property
  invFun := IntegralTower.doubleCoverMap σ.val.symm.toRingHom P P
    ((coefficientStabilizer P).inv_mem σ.property)
  left_inv z := by
    apply QuadraticAlgebra.ext <;> ext n <;>
      simp [IntegralTower.doubleCoverMap]
  right_inv z := by
    apply QuadraticAlgebra.ext <;> ext n <;>
      simp [IntegralTower.doubleCoverMap]
  map_add' := (IntegralTower.doubleCoverMap σ.val.toRingHom P P σ.property).map_add
  map_mul' := (IntegralTower.doubleCoverMap σ.val.toRingHom P P σ.property).map_mul

/-- The coefficient action fixes both original curve coordinates and acts
semilinearly on their coefficients. -/
def coefficientCurveAction (P : R[X]) :
    coefficientStabilizer P →*
      (IntegralTower.doubleCover P ≃+* IntegralTower.doubleCover P) where
  toFun := coefficientCurveEquiv P
  map_one' := by
    apply RingEquiv.ext
    intro z
    apply QuadraticAlgebra.ext <;> ext n <;>
      simp [coefficientCurveEquiv, IntegralTower.doubleCoverMap]
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro z
    apply QuadraticAlgebra.ext <;> ext n <;>
      simp [coefficientCurveEquiv, IntegralTower.doubleCoverMap]

theorem coefficient_curve_coordinates (P : R[X]) (σ : coefficientStabilizer P) :
    coefficientCurveAction P σ (⟨X, 0⟩ : IntegralTower.doubleCover P) = ⟨X, 0⟩ ∧
    coefficientCurveAction P σ (⟨0, 1⟩ : IntegralTower.doubleCover P) = ⟨0, 1⟩ ∧
    ∀ r : R, coefficientCurveAction P σ (⟨C r, 0⟩ : IntegralTower.doubleCover P) =
      ⟨C (σ.val r), 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply QuadraticAlgebra.ext <;>
      simp [coefficientCurveAction, coefficientCurveEquiv, IntegralTower.doubleCoverMap]
  · apply QuadraticAlgebra.ext <;>
      simp [coefficientCurveAction, coefficientCurveEquiv, IntegralTower.doubleCoverMap]
  · intro r
    apply QuadraticAlgebra.ext <;>
      simp [coefficientCurveAction, coefficientCurveEquiv, IntegralTower.doubleCoverMap]

/-- This action is defined on the actual fraction field of the curve ring. -/
def coefficientFunctionFieldAction (P : R[X]) [IsDomain (IntegralTower.doubleCover P)] :
    coefficientStabilizer P →*
      (FractionRing (IntegralTower.doubleCover P) ≃+*
        FractionRing (IntegralTower.doubleCover P)) :=
  (IsFractionRing.ringEquivOfRingEquivHom
    (IntegralTower.doubleCover P) (FractionRing (IntegralTower.doubleCover P))).comp
      (coefficientCurveAction P)

theorem coefficient_function_field_order (P : R[X])
    [IsDomain (IntegralTower.doubleCover P)] (σ : coefficientStabilizer P)
    (n : ℕ) (finite_order : σ.val ^ n = 1) :
    coefficientFunctionFieldAction P σ ^ n = 1 := by
  have hs : σ ^ n = 1 := Subtype.ext finite_order
  rw [← map_pow, hs, map_one]

theorem coefficient_function_field_integral (P : R[X])
    [IsDomain (IntegralTower.doubleCover P)] (σ : coefficientStabilizer P)
    (z : IntegralTower.doubleCover P) :
    coefficientFunctionFieldAction P σ
      (algebraMap (IntegralTower.doubleCover P) (FractionRing (IntegralTower.doubleCover P)) z) =
    algebraMap (IntegralTower.doubleCover P) (FractionRing (IntegralTower.doubleCover P))
      (coefficientCurveAction P σ z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (coefficientCurveAction P σ) z

#print axioms coefficient_curve_coordinates
#print axioms coefficient_function_field_order
#print axioms coefficient_function_field_integral
end
end BealCM.FiveFibre.InertiaSupport
