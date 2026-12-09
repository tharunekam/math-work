import FiveCurvePrincipalSupport
import FiveClosedOpenClasses
import FiveIntegralPointIdeals
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- Compatibility on actual integral coefficients gives compatibility of the induced residue embedding. -/
theorem residue_embedding_commutes
    {B C K : Type*} [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra B C] [IsLocalHom (algebraMap B C)]
    [Field K] [Algebra (IsLocalRing.ResidueField B) K]
    (reduction : C →+* K) [IsLocalHom reduction]
    (compatible : ∀ coefficient : B,
      reduction (algebraMap B C coefficient) =
        algebraMap (IsLocalRing.ResidueField B) K (IsLocalRing.residue B coefficient))
    (coefficient : IsLocalRing.ResidueField B) :
    IsLocalRing.ResidueField.lift reduction
        (algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) coefficient) =
      algebraMap (IsLocalRing.ResidueField B) K coefficient := by
  obtain ⟨integral, rfl⟩ := IsLocalRing.residue_surjective (R := B) coefficient
  rw [IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.lift_residue_apply, compatible]

/-- Geometric principality of a finite point product on the actual closed open has finite support. -/
theorem closed_point_product_finite_support
    {K ι : Type*} [Field K] [Fintype ι] (u v : ι → K)
    (principal :
      ((∏ index, pointIdeal (branchPolynomial (0 : K)) (u index) (v index)).map
        (closedCurveMap K)).IsPrincipal) :
    ∃ coefficients : Finset K,
      ∀ (k : Type*) [Field k] (f : k →+* K) (u' v' : ι → k),
        (∀ index, f (u' index) = u index) →
        (∀ index, f (v' index) = v index) →
        (∀ coefficient ∈ coefficients, coefficient ∈ Set.range f) →
        ((∏ index, pointIdeal (branchPolynomial (0 : k)) (u' index) (v' index)).map
          (closedCurveMap k)).IsPrincipal := by
  classical
  obtain ⟨coefficients, descend⟩ := finite_support_for_localized_principality
    (Bopen := closedOpen K) (branchPolynomial (0 : K))
    (∏ index, pointIdeal (branchPolynomial (0 : K)) (u index) (v index)) principal
  refine ⟨coefficients, ?_⟩
  intro k field_k f u' v' abscissae ordinates captured
  have compatible :
      (branchPolynomial (0 : k)).map f = branchPolynomial (0 : K) := by
    simp [branchPolynomial]
  apply descend k f (branchPolynomial (0 : k)) compatible
    (∏ index, pointIdeal (branchPolynomial (0 : k)) (u' index) (v' index))
    (closedOpen k)
  · change (Ideal.mapHom (doubleCoverMap f (branchPolynomial (0 : k))
        (branchPolynomial (0 : K)) compatible))
      (∏ index, pointIdeal (branchPolynomial (0 : k)) (u' index) (v' index)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro index _
    rw [point_ideal_basechange, abscissae index, ordinates index]
  · exact captured

/-- One finite coefficient set makes the actual closed point product principal
over every compatible complete-model residue field realizing those coefficients. -/
theorem closed_point_product_principal_after_realization
    {B K ι : Type*} [CommRing B] [IsLocalRing B]
    [Field K] [Algebra (IsLocalRing.ResidueField B) K] [Fintype ι]
    (u v : ι → IsLocalRing.ResidueField B)
    (principal :
      ((∏ index, pointIdeal (branchPolynomial (0 : K))
        (algebraMap (IsLocalRing.ResidueField B) K (u index))
        (algebraMap (IsLocalRing.ResidueField B) K (v index))).map
          (closedCurveMap K)).IsPrincipal) :
    ∃ coefficients : Finset K,
      ∀ (C : Type*) [CommRing C] [IsLocalRing C] [Algebra B C]
        [IsLocalHom (algebraMap B C)]
        (reduction : C →+* K) [IsLocalHom reduction],
        (∀ coefficient : B,
          reduction (algebraMap B C coefficient) =
            algebraMap (IsLocalRing.ResidueField B) K (IsLocalRing.residue B coefficient)) →
        (∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient) →
        ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField C))
          (algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (u index))
          (algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (v index))).map
            (closedCurveMap (IsLocalRing.ResidueField C))).IsPrincipal := by
  obtain ⟨coefficients, descend⟩ := closed_point_product_finite_support
    (fun index => algebraMap (IsLocalRing.ResidueField B) K (u index))
    (fun index => algebraMap (IsLocalRing.ResidueField B) K (v index)) principal
  refine ⟨coefficients, ?_⟩
  intro C ring_C local_C algebra_BC local_BC reduction local_reduction compatible realized
  apply descend (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField.lift reduction)
    (fun index => algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (u index))
    (fun index => algebraMap (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField C) (v index))
  · intro index
    exact residue_embedding_commutes reduction compatible (u index)
  · intro index
    exact residue_embedding_commutes reduction compatible (v index)
  · intro coefficient member
    obtain ⟨lift, equal⟩ := realized coefficient member
    exact ⟨IsLocalRing.residue C lift,
      (IsLocalRing.ResidueField.lift_residue_apply reduction lift).trans equal⟩

#print axioms residue_embedding_commutes
#print axioms closed_point_product_finite_support
#print axioms closed_point_product_principal_after_realization

end
end BealCM.FiveFibre.GeometricOdd
