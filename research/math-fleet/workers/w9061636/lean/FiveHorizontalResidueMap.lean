import FiveHorizontalClassMap

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

variable {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover (P.map (algebraMap R K)))]
    [IsDedekindDomain (doubleCover (P.map (IsLocalRing.residue R)))]

/-- Actual residue reduction on the horizontal subgroup, with
representative independence proved from primitive integral relations. -/
def horizontalResidueSpecialization :
    goodHorizontalClasses P (IsLocalRing.residue R) model (algebraMap R K) →*
      ClassGroup (doubleCover (P.map (IsLocalRing.residue R))) :=
  goodHorizontalSpecialization P (IsLocalRing.residue R) model (algebraMap R K)
    (fun first second same =>
      horizontal_point_class_eq_reduces P monic degree model
        first.abscissae first.ordinates first.onCurve
        second.abscissae second.ordinates second.onCurve same)

theorem horizontal_residue_specialization_family (family : GoodPointFamily P) :
    horizontalResidueSpecialization P monic degree model
      (goodHorizontalClassOfFamily P (IsLocalRing.residue R) model
        (algebraMap R K) family) = family.toClass (IsLocalRing.residue R) :=
  good_horizontal_specialization_family P (IsLocalRing.residue R) model
    (algebraMap R K) _ family

#print axioms horizontalResidueSpecialization
#print axioms horizontal_residue_specialization_family

end
end BealCM.FiveFibre.GeometricOdd
