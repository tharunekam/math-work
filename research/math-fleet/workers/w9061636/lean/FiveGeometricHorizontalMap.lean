import FiveHorizontalClassMap
import FiveGeometricPrincipalReduction

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

variable {R K Ωg Ωc : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)

theorem geometric_residue_model :
    P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
      (IsLocalRing.residue R)) = X ^ 5 - X := by
  rw [← Polynomial.map_map, model]
  simp

variable [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]

/-- The actual geometric affine subgroup represented by integral good sections. -/
abbrev geometricHorizontalClasses :=
  goodHorizontalClasses P
    ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R))
    (geometric_residue_model P model)
    ((algebraMap K Ωg).comp (algebraMap R K))

/-- Actual reduction of good horizontal families depends only on
their geometric generic affine ideal class. -/
theorem geometric_horizontal_family_class_reduces
    (first second : GoodPointFamily P)
    (same :
      first.toClass ((algebraMap K Ωg).comp (algebraMap R K)) =
      second.toClass ((algebraMap K Ωg).comp (algebraMap R K))) :
    first.toClass ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
      (IsLocalRing.residue R)) =
    second.toClass ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
      (IsLocalRing.residue R)) := by
  let f := (algebraMap K Ωg).comp (algebraMap R K)
  let q := (algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R)
  have model_q : P.map q = X ^ 5 - X := geometric_residue_model P model
  let family := first.append second.opposite
  have generic_one : family.toClass f = 1 := by
    rw [GoodPointFamily.append_class, GoodPointFamily.opposite_class q model_q f,
      same, mul_inv_cancel]
  have principal := (point_product_class_one_iff (P.map f)
    (fun j => f (family.abscissae j)) (fun j => f (family.ordinates j))).mp generic_one
  have reduced := geometric_horizontal_principality_reduces (K := K) (Ωg := Ωg) (Ωc := Ωc)
    P monic degree model family.abscissae family.ordinates family.onCurve
      (by simpa only [Polynomial.map_map, RingHom.comp_apply] using principal)
  have principal_q :
      (∏ j, pointIdeal (P.map q)
        (q (family.abscissae j)) (q (family.ordinates j))).IsPrincipal := by
    simpa only [model_q, branchPolynomial, add_zero, RingHom.comp_apply] using reduced
  have closed_one : family.toClass q = 1 :=
    (point_product_class_one_iff _ _ _).mpr principal_q
  rw [GoodPointFamily.append_class, GoodPointFamily.opposite_class q model_q q] at closed_one
  exact div_eq_one.mp (by simpa only [div_eq_mul_inv] using closed_one)

/-- The actual specialization homomorphism on geometrically
represented horizontal classes, with geometric representative
independence supplied by finite complete coefficient descent. -/
def geometricHorizontalSpecialization :
    goodHorizontalClasses P
      ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R))
      (geometric_residue_model P model)
      ((algebraMap K Ωg).comp (algebraMap R K)) →*
    ClassGroup (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R)))) :=
  goodHorizontalSpecialization P
    ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R))
    (geometric_residue_model P model) ((algebraMap K Ωg).comp (algebraMap R K))
    (geometric_horizontal_family_class_reduces P monic degree model)

theorem geometric_horizontal_specialization_family (family : GoodPointFamily P) :
    geometricHorizontalSpecialization P monic degree model
      (goodHorizontalClassOfFamily P
        ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R))
        (geometric_residue_model P model)
        ((algebraMap K Ωg).comp (algebraMap R K)) family) =
    family.toClass ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
      (IsLocalRing.residue R)) :=
  good_horizontal_specialization_family P _ _ _ _ family

theorem geometric_horizontal_specialization_apply
    (x : geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model)
    (family : GoodPointFamily P)
    (represents : family.toClass ((algebraMap K Ωg).comp (algebraMap R K)) = x.val) :
    geometricHorizontalSpecialization P monic degree model x =
      family.toClass ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R)) :=
  good_horizontal_specialization_apply P _ _ _ _ x family represents

#print axioms geometric_residue_model
#print axioms geometric_horizontal_family_class_reduces
#print axioms geometricHorizontalClasses
#print axioms geometricHorizontalSpecialization
#print axioms geometric_horizontal_specialization_family
#print axioms geometric_horizontal_specialization_apply

end
end BealCM.FiveFibre.GeometricOdd
