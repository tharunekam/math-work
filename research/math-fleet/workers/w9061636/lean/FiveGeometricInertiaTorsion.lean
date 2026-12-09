import FiveHorizontalTorsionAction
import FiveGeometricTorsionInjection
import FiveGenericCommonOpenDedekind

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen LocalizedTorsion

/-- Genuine integral, generic and closed common-open action squares
construct a geometric horizontal torsion action whose specialization
equivariance follows from actual point transport and reduction. -/
theorem geometric_inertia_torsion_action
    {R K Ωg Ωc A S : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [CommRing A] [CommRing S] [IsDedekindDomain S]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    (generic : A →+* S) (reduction : A →+* closedOpen Ωc)
    (generic_affine : doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))) →+* S)
    (generic_injective : Function.Injective generic_affine)
    (localization :
      letI : Algebra (doubleCover
        (P.map ((algebraMap K Ωg).comp (algebraMap R K)))) S :=
          generic_affine.toAlgebra
      IsLocalization.Away
        (ycoord (P.map ((algebraMap K Ωg).comp (algebraMap R K)))) S)
    (generic_square : generic.comp (algebraMap (doubleCover P) A) =
      generic_affine.comp
        (doubleCoverMap ((algebraMap K Ωg).comp (algebraMap R K)) P _ rfl))
    (closed_square : reduction.comp (algebraMap (doubleCover P) A) =
      (closedModelMap _ (geometric_residue_model P model)).comp
        (doubleCoverMap
          ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R))
          P _ rfl))
    (σ : R ≃+* R) (χ : A ≃+* A)
    (coefficients : ∀ r,
      χ (algebraMap (doubleCover P) A (scalar P r)) =
        algebraMap (doubleCover P) A (scalar P (σ r)))
    (generic_action : S ≃+* S) (closed_action : closedOpen Ωc ≃+* closedOpen Ωc)
    (generic_action_square :
      generic.comp χ.toRingHom = generic_action.toRingHom.comp generic)
    (closed_action_square :
      reduction.comp χ.toRingHom = closed_action.toRingHom.comp reduction)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (p : ℕ) (odd : Odd p) :
    let H := geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model
    ∃ action : powerTorsion H p →* powerTorsion H p,
      (∀ x, classMap generic_affine generic_injective (action x).val.val =
        classEquiv generic_action
          (classMap generic_affine generic_injective x.val.val)) ∧
      ∀ x, geometricTorsionSpecialization P monic degree model p (action x) =
        torsionMap (classEquiv closed_action).toMonoidHom p
          (geometricTorsionSpecialization P monic degree model p x) := by
  have : IsDedekindDomain (closedOpen Ωc) := closed_open_dedekind_of_char_five Ωc
  let f := (algebraMap K Ωg).comp (algebraMap R K)
  let q := (algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R)
  have reduced_model : P.map q = X ^ 5 - X := geometric_residue_model P model
  have injective_f : Function.Injective f :=
    (algebraMap K Ωg).injective.comp (IsFractionRing.injective R K)
  have distinct : Function.Injective (fun j : Fin 5 => f (roots j)) :=
    branch_distinct_from_reduction (IsLocalRing.residue R) f injective_f roots
      (by rw [← factor]; exact model)
  have generic_factor : P.map f = ∏ j : Fin 5, X - C (f (roots j)) := by
    rw [factor]
    simp only [map_prod, Polynomial.map_sub, map_X, map_C]
  let respects := geometric_horizontal_family_class_reduces
    (K := K) (Ωg := Ωg) (Ωc := Ωc) P monic degree model
  let action := horizontalTorsionAction P q reduced_model f
    generic_affine generic_injective
    (closedModelMap _ reduced_model) (closed_model_map_injective _ reduced_model)
    respects generic reduction generic_square closed_square σ χ coefficients
    generic_action closed_action generic_action_square closed_action_square
    (fun j => f (roots j)) distinct generic_factor localization p odd
  refine ⟨action, ?_, ?_⟩
  · intro x
    exact horizontal_torsion_action_generic P q reduced_model f
      generic_affine generic_injective
      (closedModelMap _ reduced_model) (closed_model_map_injective _ reduced_model)
      respects generic reduction generic_square closed_square σ χ coefficients
      generic_action closed_action generic_action_square closed_action_square
      (fun j => f (roots j)) distinct generic_factor localization p odd x
  · intro x
    exact horizontal_torsion_action_specialization P q reduced_model f
      generic_affine generic_injective
      (closedModelMap _ reduced_model) (closed_model_map_injective _ reduced_model)
      respects generic reduction generic_square closed_square σ χ coefficients
      generic_action closed_action generic_action_square closed_action_square
      (fun j => f (roots j)) distinct generic_factor localization p odd x

#print axioms geometric_inertia_torsion_action

end
end BealCM.FiveFibre.GeometricOdd
