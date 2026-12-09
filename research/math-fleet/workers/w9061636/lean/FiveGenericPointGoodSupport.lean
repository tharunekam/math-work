import FiveNonintegralGoodSupport
import FiveBranchGoodSupport

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- Every generic point of the registered good odd model has a positive
finite good horizontal representative after an actual finite complete
coefficient extension. Two nonzero principal scalars witness the
equality in the same generic coordinate ring. -/
theorem generic_point_good_support {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (x y : K) (point : y ^ 2 = (P.map (algebraMap R K)).eval x) :
    ∃ Q : R[X], Q.Monic ∧
      let L := (Q.map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let Pc := P.map (algebraMap R C)
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover (Pc.map f)),
          (∀ j, (v j) ^ 2 = Pc.eval (u j)) ∧
          (∀ j, IsUnit (v j)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          pointIdeal (Pc.map f) (algebraMap K L x) (algebraMap K L y) *
            Ideal.span {a} =
          (∏ j : Fin n, pointIdeal (Pc.map f) (f (u j)) (f (v j))) *
            Ideal.span {b} := by
  classical
  by_cases integral : IsLocalization.IsInteger R x
  · obtain ⟨u, v, abscissa, ordinate, relation⟩ :=
      integral_point_coordinates P x y point integral
    by_cases branch : IsLocalRing.residue R v = 0
    · obtain ⟨Q, qmonic, _qdegree, dvr, fraction, complete, finite,
        U, V, a, b, points, units, an, bn, principal⟩ :=
        integral_branch_point_good_support (K := K) P monic degree model u v relation branch
      refine ⟨Q, qmonic, dvr, fraction, complete, finite, 4, U, V, a, b,
        points, units, an, bn, ?_⟩
      let L := (Q.map (algebraMap R K)).SplittingField
      let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
      let C := integralClosure R L
      have constants (r : R) :
          algebraMap K L (algebraMap R K r) = algebraMap C L (algebraMap R C r) := by
        rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R C L]
      rw [← abscissa, ← ordinate, constants, constants]
      exact principal
    · have unit : IsUnit v :=
        (isUnit_map_iff (IsLocalRing.residue R) v).mp (isUnit_iff_ne_zero.mpr branch)
      refine ⟨1, monic_one, ?_⟩
      let L := ((1 : R[X]).map (algebraMap R K)).SplittingField
      let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
      let C := integralClosure R L
      let inc := algebraMap R C
      let f := algebraMap C L
      let Pc := P.map inc
      obtain ⟨dvr, fraction, complete, finite, _split⟩ :=
        finite_complete_splitting_order R K (1 : R[X]) monic_one
      have : IsDiscreteValuationRing C := dvr
      have point_c : (inc v) ^ 2 = Pc.eval (inc u) := by
        simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc relation
      have constants (r : R) : algebraMap K L (algebraMap R K r) = f (inc r) := by
        change algebraMap K L (algebraMap R K r) = algebraMap C L (algebraMap R C r)
        rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R C L]
      refine ⟨dvr, fraction, complete, finite, 1, (fun _ => inc u), (fun _ => inc v),
        1, 1, (fun _ => point_c), (fun _ => unit.map inc), one_ne_zero, one_ne_zero, ?_⟩
      rw [← abscissa, ← ordinate, constants, constants]
      simp
  · obtain ⟨Q, quartics, dvr, fraction, complete, finite,
      U, V, a, b, points, units, an, bn, principal⟩ :=
      nonintegral_point_good_support P monic degree model x y point integral
    have product_monic : (∏ j : Fin 5, Q j).Monic :=
      monic_prod_of_monic Finset.univ Q (fun j _ => (quartics j).1)
    refine ⟨∏ j : Fin 5, Q j, product_monic, dvr, fraction, complete, finite, ?_⟩
    let L := ((∏ j : Fin 5, Q j).map (algebraMap R K)).SplittingField
    let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R L
    let Pc := P.map (algebraMap R C)
    let f := algebraMap C L
    let e : Fin 20 ≃ Fin 5 × Fin 4 := Fintype.equivOfCardEq (by norm_num)
    refine ⟨20, (fun j => U (e j).1 (e j).2), (fun j => V (e j).1 (e j).2),
      a, b, (fun j => points (e j).1 (e j).2),
      (fun j => units (e j).1 (e j).2), an, bn, ?_⟩
    have product :
        (∏ j : Fin 20, pointIdeal (Pc.map f)
          (f (U (e j).1 (e j).2)) (f (V (e j).1 (e j).2))) =
        ∏ j : Fin 5, ∏ l : Fin 4, pointIdeal (Pc.map f) (f (U j l)) (f (V j l)) := by
      calc
        _ = ∏ j : Fin 5 × Fin 4,
            pointIdeal (Pc.map f) (f (U j.1 j.2)) (f (V j.1 j.2)) :=
          Fintype.prod_equiv e _ _ (fun _ => rfl)
        _ = _ := by rw [Fintype.prod_prod_type]
    rw [product]
    exact principal

#print axioms generic_point_good_support

end
end BealCM.FiveFibre.GeometricOdd
