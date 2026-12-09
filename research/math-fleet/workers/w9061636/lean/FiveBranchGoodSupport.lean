import FiveFiniteBranchMove
import FivePointProductPairs

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A branch-reducing integral point has an actual positive good
four-point representative over its finite complete quartic splitting
extension, with explicit principal scaling witnesses. -/
theorem integral_branch_point_good_support {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u v : R) (point : v ^ 2 = P.eval u) (ordinate : IsLocalRing.residue R v = 0) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = 4 ∧
      let L := (Q.map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let inc := algebraMap R C
      let Pc := P.map inc
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite R C ∧
        ∃ (u' v' : Fin 4 → C) (a b : doubleCover (Pc.map f)),
          (∀ j, (v' j) ^ 2 = Pc.eval (u' j)) ∧
          (∀ j, IsUnit (v' j)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          pointIdeal (Pc.map f) (f (inc u)) (f (inc v)) * Ideal.span {a} =
            (∏ j : Fin 4, pointIdeal (Pc.map f) (f (u' j)) (f (v' j))) *
              Ideal.span {b} := by
  classical
  obtain ⟨Q, quartic_monic, quartic_degree, factor⟩ :=
    branch_line_quartic P monic degree u v point
  refine ⟨Q, quartic_monic, quartic_degree, ?_⟩
  let L := (Q.map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  let inc := algebraMap R C
  let Pc := P.map inc
  let f := algebraMap C L
  obtain ⟨dvr, complete, finite, roots, z, points, units, _distinct, nonzero, principal⟩ :=
    finite_complete_branch_move R K P Q u v point model ordinate
      quartic_monic quartic_degree factor
  have : IsDiscreteValuationRing C := dvr
  have : IsFractionRing C L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R K L C
  have : Module.Finite R C := finite
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R L
  have : IsLocalHom inc := inferInstance
  let q := IsLocalRing.residue C
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField C) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  have commute : q.comp inc = residue_map.comp (IsLocalRing.residue R) :=
    (IsLocalRing.ResidueField.map_comp_residue inc).symm
  have model_c : Pc.map q = X ^ 5 - X := by
    dsimp [Pc]
    rw [Polynomial.map_map, commute, ← Polynomial.map_map, model]
    simp
  let ordinates : Fin 4 → C := fun j => inc v + roots j - inc u
  let H : L[X] := ∏ j : Fin 4, X - Polynomial.C (f (roots j))
  let a := algebraMap L[X] (doubleCover (Pc.map f)) H
  have pair :
      (∏ j : Fin 4, pointIdeal (Pc.map f) (f (roots j)) (f (ordinates j))) *
        (∏ j : Fin 4, pointIdeal (Pc.map f) (f (roots j)) (f (-ordinates j))) =
      Ideal.span {a} :=
    point_product_opposite_pair_basechange q f Pc model_c roots ordinates points
  have a_nonzero : a ≠ 0 := by
    intro zero
    have polynomial : H = 0 := congrArg QuadraticAlgebra.re zero
    have monicH : H.Monic :=
      monic_prod_of_monic Finset.univ _ (fun j _ => monic_X_sub_C (f (roots j)))
    exact monicH.ne_zero polynomial
  refine ⟨dvr, inferInstance, complete, finite, roots, (fun j => -ordinates j), a, z,
    ?_, ?_, a_nonzero, nonzero, ?_⟩
  · intro j
    simpa only [neg_sq] using points j
  · intro j
    exact (units j).neg
  · rw [← pair, ← mul_assoc, principal, mul_comm]

#print axioms integral_branch_point_good_support

end
end BealCM.FiveFibre.GeometricOdd
