import FiveDoubleCoverHomExt
import Mathlib.RingTheory.Localization.Ideal

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

variable {R A : Type*} [CommRing R] [CommRing A]
    (P : R[X]) [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]

/-- Evaluation at an integral point with unit ordinate extends to the
actual ordinate localization. -/
def localizedPointEval (u v : R) (relation : v ^ 2 = P.eval u)
    (unit : IsUnit v) : A →+* R :=
  IsLocalization.Away.lift (ycoord P)
    (show IsUnit (evalPoint P u v relation (ycoord P)) by
      simpa [evalPoint, ycoord] using unit)

theorem localized_point_eval_on_base (u v : R) (relation : v ^ 2 = P.eval u)
    (unit : IsUnit v) (z : doubleCover P) :
    localizedPointEval P u v relation unit (algebraMap (doubleCover P) A z) =
      evalPoint P u v relation z :=
  IsLocalization.Away.lift_eq (ycoord P) _ z

/-- Extending the actual horizontal point ideal to the ordinate open
gives precisely the kernel of its extended evaluation. -/
theorem localized_point_kernel (u v : R) (relation : v ^ 2 = P.eval u)
    (unit : IsUnit v) :
    (pointIdeal P u v).map (algebraMap (doubleCover P) A) =
      RingHom.ker (localizedPointEval P u v relation unit : A →+* R) := by
  let e : A →+* R := localizedPointEval P u v relation unit
  have contracted : (RingHom.ker e).under (doubleCover P) = pointIdeal P u v := by
    rw [point_kernel P u v relation]
    apply Ideal.ext
    intro z
    change e (algebraMap (doubleCover P) A z) = 0 ↔ evalPoint P u v relation z = 0
    rw [localized_point_eval_on_base]
  rw [← contracted]
  exact IsLocalization.map_under (Submonoid.powers (ycoord P)) A (RingHom.ker e)

/-- A coefficient retraction from the actual ordinate open is evaluation
at an integral point whose ordinate is a unit. -/
theorem localized_retraction_is_point (e : A →+* R)
    (coefficients : ∀ r, e (algebraMap (doubleCover P) A (scalar P r)) = r) :
    let u := e (algebraMap (doubleCover P) A (xcoord P))
    let v := e (algebraMap (doubleCover P) A (ycoord P))
    IsUnit v ∧ v ^ 2 = P.eval u ∧
      (pointIdeal P u v).map (algebraMap (doubleCover P) A) = RingHom.ker e := by
  let u := e (algebraMap (doubleCover P) A (xcoord P))
  let v := e (algebraMap (doubleCover P) A (ycoord P))
  change IsUnit v ∧ v ^ 2 = P.eval u ∧
    (pointIdeal P u v).map (algebraMap (doubleCover P) A) = RingHom.ker e
  have unit : IsUnit v := (IsLocalization.Away.algebraMap_isUnit
    (S := A) (ycoord P)).map e
  have polynomials :
      (e.comp (algebraMap (doubleCover P) A)).comp
          (algebraMap R[X] (doubleCover P)) =
        Polynomial.evalRingHom u := by
    apply Polynomial.ringHom_ext
    · exact coefficients
    · rfl
  have curve : (ycoord P) ^ 2 = algebraMap R[X] (doubleCover P) P := by
    change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have relation : v ^ 2 = P.eval u := by
    calc
      v ^ 2 = (e.comp (algebraMap (doubleCover P) A)) ((ycoord P) ^ 2) :=
        (map_pow _ _ _).symm
      _ = (e.comp (algebraMap (doubleCover P) A))
          (algebraMap R[X] (doubleCover P) P) := congrArg _ curve
      _ = P.eval u := RingHom.congr_fun polynomials P
  have on_base :
      e.comp (algebraMap (doubleCover P) A) = evalPoint P u v relation := by
    apply double_cover_hom_ext P
    · intro r
      simpa [evalPoint, scalar] using coefficients r
    · simp [u, evalPoint, xcoord]
    · simp [v, evalPoint, ycoord]
  have contracted : (RingHom.ker e).under (doubleCover P) = pointIdeal P u v := by
    rw [point_kernel P u v relation]
    apply Ideal.ext
    intro z
    change (e.comp (algebraMap (doubleCover P) A)) z = 0 ↔
      evalPoint P u v relation z = 0
    rw [on_base]
  refine ⟨unit, relation, ?_⟩
  rw [← contracted]
  exact IsLocalization.map_under (Submonoid.powers (ycoord P)) A (RingHom.ker e)

/-- Semilinear transport sends an evaluation kernel to the kernel of the
actual transported evaluation. -/
theorem transported_evaluation_kernel (e : A →+* R) (σ : R ≃+* R) (χ : A ≃+* A) :
    (RingHom.ker e).map χ.toRingHom =
      RingHom.ker (σ.toRingHom.comp (e.comp χ.symm.toRingHom)) := by
  apply Ideal.ext
  intro z
  constructor
  · intro member
    obtain ⟨a, zero, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective χ.toRingHom χ.surjective).mp member
    change e a = 0 at zero
    change σ (e (χ.symm (χ a))) = 0
    rw [χ.symm_apply_apply, zero, map_zero]
  · intro member
    change σ (e (χ.symm z)) = 0 at member
    have zero : e (χ.symm z) = 0 := σ.injective (by simpa only [map_zero] using member)
    exact (Ideal.mem_map_iff_of_surjective χ.toRingHom χ.surjective).mpr
      ⟨χ.symm z, zero, χ.apply_symm_apply z⟩

/-- An actual semilinear automorphism of the ordinate localization sends
every good integral horizontal point ideal to another such point ideal. -/
theorem localized_point_transport (σ : R ≃+* R) (χ : A ≃+* A)
    (coefficients : ∀ r,
      χ (algebraMap (doubleCover P) A (scalar P r)) =
        algebraMap (doubleCover P) A (scalar P (σ r)))
    (u v : R) (relation : v ^ 2 = P.eval u) (unit : IsUnit v) :
    ∃ u' v' : R, (v') ^ 2 = P.eval u' ∧ IsUnit v' ∧
      ((pointIdeal P u v).map (algebraMap (doubleCover P) A)).map χ.toRingHom =
        (pointIdeal P u' v').map (algebraMap (doubleCover P) A) := by
  let e : A →+* R := localizedPointEval P u v relation unit
  let moved : A →+* R := σ.toRingHom.comp (e.comp χ.symm.toRingHom)
  have inverse_coefficients (r : R) :
      χ.symm (algebraMap (doubleCover P) A (scalar P r)) =
        algebraMap (doubleCover P) A (scalar P (σ.symm r)) := by
    apply χ.injective
    rw [χ.apply_symm_apply, coefficients, σ.apply_symm_apply]
  have moved_coefficients (r : R) :
      moved (algebraMap (doubleCover P) A (scalar P r)) = r := by
    change σ (e (χ.symm (algebraMap (doubleCover P) A (scalar P r)))) = r
    rw [inverse_coefficients, localized_point_eval_on_base]
    simp [evalPoint, scalar]
  obtain ⟨moved_unit, moved_relation, moved_kernel⟩ :=
    localized_retraction_is_point P moved moved_coefficients
  refine ⟨moved (algebraMap (doubleCover P) A (xcoord P)),
    moved (algebraMap (doubleCover P) A (ycoord P)),
    moved_relation, moved_unit, ?_⟩
  rw [localized_point_kernel P u v relation unit, transported_evaluation_kernel e σ χ]
  exact moved_kernel.symm

/-- Finite products of good horizontal points remain finite products of
good horizontal points under the actual common-open action. -/
theorem localized_point_product_transport {ι : Type*} [Fintype ι]
    (σ : R ≃+* R) (χ : A ≃+* A)
    (coefficients : ∀ r,
      χ (algebraMap (doubleCover P) A (scalar P r)) =
        algebraMap (doubleCover P) A (scalar P (σ r)))
    (u v : ι → R) (relations : ∀ j, (v j) ^ 2 = P.eval (u j))
    (units : ∀ j, IsUnit (v j)) :
    ∃ u' v' : ι → R, (∀ j, (v' j) ^ 2 = P.eval (u' j)) ∧
      (∀ j, IsUnit (v' j)) ∧
      ((∏ j, pointIdeal P (u j) (v j)).map
        (algebraMap (doubleCover P) A)).map χ.toRingHom =
        (∏ j, pointIdeal P (u' j) (v' j)).map (algebraMap (doubleCover P) A) := by
  classical
  choose u' v' relations' units' ideals using fun j =>
    localized_point_transport P σ χ coefficients (u j) (v j) (relations j) (units j)
  refine ⟨u', v', relations', units', ?_⟩
  change (Ideal.mapHom χ.toRingHom)
      ((Ideal.mapHom (algebraMap (doubleCover P) A)) (∏ j, pointIdeal P (u j) (v j))) =
    (Ideal.mapHom (algebraMap (doubleCover P) A)) (∏ j, pointIdeal P (u' j) (v' j))
  rw [map_prod, map_prod, map_prod]
  exact Finset.prod_congr rfl (fun j _ => ideals j)

#print axioms localized_point_eval_on_base
#print axioms localized_point_kernel
#print axioms localized_retraction_is_point
#print axioms transported_evaluation_kernel
#print axioms localized_point_transport
#print axioms localized_point_product_transport

end
end BealCM.FiveFibre.GeometricOdd
