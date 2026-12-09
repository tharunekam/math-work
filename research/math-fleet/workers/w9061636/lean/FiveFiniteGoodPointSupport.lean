import FiveFinitePointwiseGoodSupport

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A whole finite generic point divisor has positive good horizontal
support over one actual finite complete coefficient extension. All
individual splitting fields and all principal witnesses are transported
into the splitting field of one finite product. -/
theorem finite_generic_point_good_support {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (x y : ι → K) (given_points : ∀ j, (y j) ^ 2 =
      (P.map (algebraMap R K)).eval (x j)) :
    ∃ Q : ι → R[X], (∀ j, (Q j).Monic) ∧
      let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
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
          (∏ j : ι, pointIdeal (Pc.map f) (algebraMap K L (x j))
            (algebraMap K L (y j))) * Ideal.span {a} =
          (∏ j : Fin n, pointIdeal (Pc.map f) (f (u j)) (f (v j))) *
            Ideal.span {b} := by
  classical
  obtain ⟨Q, qmonic, dvr, fraction, complete, finite, point_support⟩ :=
    finite_generic_pointwise_good_support P monic degree model x y given_points
  refine ⟨Q, qmonic, dvr, fraction, complete, finite, ?_⟩
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  let C := integralClosure R L
  let inc := algebraMap R C
  let Pc := P.map inc
  let f := algebraMap C L
  let PL := Pc.map f
  have : IsDiscreteValuationRing C := dvr
  have degreeL : PL.natDegree = 5 :=
    ((monic.map inc).natDegree_map f).trans ((monic.natDegree_map inc).trans degree)
  have : IsDomain (doubleCover PL) := odd_chart_domain PL degreeL
  choose n U V a b points units an bn principal using point_support
  let count := Fintype.card (Sigma (fun j : ι => Fin (n j)))
  let e : Fin count ≃ Sigma (fun j : ι => Fin (n j)) :=
    Fintype.equivOfCardEq (by simp [count])
  have total :
      (∏ j : ι, pointIdeal PL (algebraMap K L (x j)) (algebraMap K L (y j))) *
        Ideal.span {∏ j : ι, a j} =
      (∏ j : ι, ∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l))) *
        Ideal.span {∏ j : ι, b j} := by
    calc
      _ = ∏ j : ι, pointIdeal PL (algebraMap K L (x j)) (algebraMap K L (y j)) *
          Ideal.span {a j} := by rw [Finset.prod_mul_distrib, Ideal.prod_span_singleton]
      _ = ∏ j : ι, (∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l))) *
          Ideal.span {b j} := Finset.prod_congr rfl (fun j _ => principal j)
      _ = _ := by rw [Finset.prod_mul_distrib, Ideal.prod_span_singleton]
  refine ⟨count, (fun j => U (e j).1 (e j).2), (fun j => V (e j).1 (e j).2),
    ∏ j : ι, a j, ∏ j : ι, b j,
    (fun j => points (e j).1 (e j).2), (fun j => units (e j).1 (e j).2),
    Finset.prod_ne_zero_iff.mpr (fun j _ => an j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => bn j), ?_⟩
  have flattened :
      (∏ j : Fin count, pointIdeal PL
        (f (U (e j).1 (e j).2)) (f (V (e j).1 (e j).2))) =
      ∏ j : ι, ∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l)) := by
    calc
      _ = ∏ j : Sigma (fun j : ι => Fin (n j)),
          pointIdeal PL (f (U j.1 j.2)) (f (V j.1 j.2)) :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sigma]
  rw [flattened]
  exact total

#print axioms finite_generic_point_good_support

end
end BealCM.FiveFibre.GeometricOdd
