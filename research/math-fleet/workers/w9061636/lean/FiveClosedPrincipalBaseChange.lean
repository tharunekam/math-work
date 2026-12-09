import FiveClosedPointSupport

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- Principality on an actual principal open is preserved by a compatible coefficient map. -/
theorem localized_principal_basechange
    {A B Aopen Bopen : Type*}
    [CommRing A] [CommRing B] [CommRing Aopen] [CommRing Bopen]
    [Algebra A Aopen] [Algebra B Bopen]
    (f : A →+* B) (denominator : A)
    [IsLocalization.Away denominator Aopen]
    [IsLocalization.Away (f denominator) Bopen]
    (I : Ideal A) (principal : (I.map (algebraMap A Aopen)).IsPrincipal) :
    ((I.map f).map (algebraMap B Bopen)).IsPrincipal := by
  let coefficientMap : A →+* Bopen := (algebraMap B Bopen).comp f
  have unit : IsUnit (coefficientMap denominator) :=
    IsLocalization.Away.algebraMap_isUnit (S := Bopen) (f denominator)
  let extension : Aopen →+* Bopen := IsLocalization.Away.lift denominator unit
  have compatible : extension.comp (algebraMap A Aopen) = coefficientMap :=
    IsLocalization.Away.lift_comp denominator unit
  have mapped :
      (I.map (algebraMap A Aopen)).map extension =
        (I.map f).map (algebraMap B Bopen) := by
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (fun map : A →+* Bopen => I.map map) compatible
  have : (I.map (algebraMap A Aopen)).IsPrincipal := principal
  rw [← mapped]
  infer_instance

/-- The finite point product on the actual closed ordinate open remains principal
after any further field extension. -/
theorem closed_point_product_principal_basechange
    {k K ι : Type*} [Field k] [Field K] [Fintype ι]
    (f : k →+* K) (u v : ι → k)
    (principal :
      ((∏ index, pointIdeal (branchPolynomial (0 : k)) (u index) (v index)).map
        (closedCurveMap k)).IsPrincipal) :
    ((∏ index, pointIdeal (branchPolynomial (0 : K)) (f (u index)) (f (v index))).map
      (closedCurveMap K)).IsPrincipal := by
  classical
  have polynomial : (branchPolynomial (0 : k)).map f = branchPolynomial (0 : K) := by
    simp [branchPolynomial]
  let coefficientChange := doubleCoverMap f (branchPolynomial (0 : k))
    (branchPolynomial (0 : K)) polynomial
  have ordinate :
      coefficientChange (ycoord (branchPolynomial (0 : k))) =
        ycoord (branchPolynomial (0 : K)) := by
    apply QuadraticAlgebra.ext <;> simp [coefficientChange, doubleCoverMap, ycoord]
  have : IsLocalization.Away
      (coefficientChange (ycoord (branchPolynomial (0 : k)))) (closedOpen K) := by
    rw [ordinate]
    infer_instance
  have mapped :
      (∏ index, pointIdeal (branchPolynomial (0 : k)) (u index) (v index)).map
        coefficientChange =
      ∏ index, pointIdeal (branchPolynomial (0 : K)) (f (u index)) (f (v index)) := by
    change (Ideal.mapHom coefficientChange)
      (∏ index, pointIdeal (branchPolynomial (0 : k)) (u index) (v index)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro index _
    exact point_ideal_basechange f _ _ polynomial (u index) (v index)
  have result := localized_principal_basechange
    (Aopen := closedOpen k) (Bopen := closedOpen K)
    coefficientChange (ycoord (branchPolynomial (0 : k)))
    (∏ index, pointIdeal (branchPolynomial (0 : k)) (u index) (v index)) principal
  rw [mapped] at result
  exact result

/-- Passing from one actual local coefficient order to another preserves the
closed point product's principality through the induced residue-field map. -/
theorem closed_point_product_principal_residue_basechange
    {C D ι : Type*} [CommRing C] [IsLocalRing C]
    [CommRing D] [IsLocalRing D] [Algebra C D]
    [IsLocalHom (algebraMap C D)] [Fintype ι]
    (u v : ι → IsLocalRing.ResidueField C)
    (principal :
      ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField C))
        (u index) (v index)).map
          (closedCurveMap (IsLocalRing.ResidueField C))).IsPrincipal) :
    ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField D))
      (algebraMap (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField D) (u index))
      (algebraMap (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField D) (v index))).map
        (closedCurveMap (IsLocalRing.ResidueField D))).IsPrincipal := by
  exact closed_point_product_principal_basechange
    (algebraMap (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField D)) u v principal

#print axioms localized_principal_basechange
#print axioms closed_point_product_principal_basechange
#print axioms closed_point_product_principal_residue_basechange

end
end BealCM.FiveFibre.GeometricOdd
