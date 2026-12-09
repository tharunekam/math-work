import FiveGeometricHorizontalMap
import FiveClosedModelClassMap

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

variable {R K Ωg Ωc : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]

/-- Actual geometric horizontal specialization into the concrete
closed common-open ideal class group. -/
def geometricOpenSpecialization :
    geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model →*
      ClassGroup (closedOpen Ωc) :=
  (classMap
    (closedModelMap _ (geometric_residue_model P model))
    (closed_model_map_injective _ (geometric_residue_model P model))).comp
      (geometricHorizontalSpecialization P monic degree model)

theorem geometric_open_specialization_apply
    (x : geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model)
    (family : GoodPointFamily P)
    (represents : family.toClass ((algebraMap K Ωg).comp (algebraMap R K)) = x.val) :
    geometricOpenSpecialization P monic degree model x =
      classMap
        (closedModelMap _ (geometric_residue_model P model))
        (closed_model_map_injective _ (geometric_residue_model P model))
        (family.toClass ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
          (IsLocalRing.residue R))) := by
  change classMap _ _ (geometricHorizontalSpecialization P monic degree model x) = _
  rw [geometric_horizontal_specialization_apply P monic degree model x family represents]

theorem geometric_open_specialization_one_iff
    (x : geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model)
    (family : GoodPointFamily P)
    (represents : family.toClass ((algebraMap K Ωg).comp (algebraMap R K)) = x.val) :
    geometricOpenSpecialization P monic degree model x = 1 ↔
      ((∏ j, pointIdeal (branchPolynomial (0 : Ωc))
        (algebraMap (IsLocalRing.ResidueField R) Ωc
          (IsLocalRing.residue R (family.abscissae j)))
        (algebraMap (IsLocalRing.ResidueField R) Ωc
          (IsLocalRing.residue R (family.ordinates j)))).map
            (closedCurveMap Ωc)).IsPrincipal := by
  rw [geometric_open_specialization_apply P monic degree model x family represents]
  exact closed_model_point_class_one_iff _ (geometric_residue_model P model) _ _

#print axioms geometricOpenSpecialization
#print axioms geometric_open_specialization_apply
#print axioms geometric_open_specialization_one_iff

end
end BealCM.FiveFibre.GeometricOdd
