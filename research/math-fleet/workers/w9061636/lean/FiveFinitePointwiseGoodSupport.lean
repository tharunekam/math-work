import FiveGenericPointGoodSupport
import FiveCommonSplittingSupport
import FiveGoodSupportBaseChange

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- All points in a finite family acquire individual good horizontal
representatives over the same actual finite complete coefficient order. -/
theorem finite_generic_pointwise_good_support {R K ι : Type*}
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
        ∀ index : ι, ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover (Pc.map f)),
          (∀ j, (v j) ^ 2 = Pc.eval (u j)) ∧
          (∀ j, IsUnit (v j)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          pointIdeal (Pc.map f) (algebraMap K L (x index))
            (algebraMap K L (y index)) * Ideal.span {a} =
          (∏ j : Fin n, pointIdeal (Pc.map f) (f (u j)) (f (v j))) *
            Ideal.span {b} := by
  classical
  choose Q qmonic support using fun j =>
    generic_point_good_support P monic degree model (x j) (y j) (given_points j)
  obtain ⟨dvr, fraction, complete, finite, embeddings⟩ :=
    common_finite_splitting_support R K Q qmonic
  refine ⟨Q, qmonic, dvr, fraction, complete, finite, ?_⟩
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  let C := integralClosure R L
  let inc := algebraMap R C
  let Pc := P.map inc
  let f := algebraMap C L
  let PL := Pc.map f
  have : IsDiscreteValuationRing C := dvr
  have point_support (j : ι) :
      ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover PL),
        (∀ l, (v l) ^ 2 = Pc.eval (u l)) ∧
        (∀ l, IsUnit (v l)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
        pointIdeal PL (algebraMap K L (x j)) (algebraMap K L (y j)) * Ideal.span {a} =
          (∏ l : Fin n, pointIdeal PL (f (u l)) (f (v l))) * Ideal.span {b} := by
    let Lj := ((Q j).map (algebraMap R K)).SplittingField
    let : Algebra R Lj := ((algebraMap K Lj).comp (algebraMap R K)).toAlgebra
    let Cj := integralClosure R Lj
    obtain ⟨_dvrj, _fractionj, _completej, _finitej,
      n, u, v, a, b, points, units, an, bn, principal⟩ := support j
    obtain ⟨embedding, inclusion, _injective, in_field⟩ := embeddings j
    obtain ⟨new_points, new_units, a', b', an', bn', new_principal⟩ :=
      good_point_support_basechange embedding inclusion in_field P (x j) (y j)
        n u v a b points units an bn principal
    exact ⟨n, (fun l => inclusion (u l)), (fun l => inclusion (v l)), a', b',
      new_points, new_units, an', bn', new_principal⟩
  exact point_support

#print axioms finite_generic_pointwise_good_support

end
end BealCM.FiveFibre.GeometricOdd
