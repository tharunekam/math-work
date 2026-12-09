import FiveFiniteBranchMove

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- One finite complete integral extension splits an entire finite
family of monic polynomials. -/
theorem finite_complete_polynomial_family {ι : Type*} [Fintype ι]
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (Q : ι → R[X]) (monic : ∀ j, (Q j).Monic) :
    let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
    letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R L
    ∃ dvr : IsDiscreteValuationRing C, letI := dvr
      IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
      Module.Finite R C ∧ ∀ j, ((Q j).map (algebraMap R C)).Splits := by
  classical
  let product := ∏ j, Q j
  have product_monic : product.Monic :=
    monic_prod_of_monic Finset.univ Q (fun j _ => monic j)
  let L := (product.map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  let C := integralClosure R L
  obtain ⟨dvr, fraction, complete, finite, split⟩ :=
    finite_complete_splitting_order R K product product_monic
  have : IsDiscreteValuationRing C := dvr
  refine ⟨dvr, fraction, complete, finite, ?_⟩
  intro j
  have all : (∏ j, (Q j).map (algebraMap R C)).Splits := by
    simpa only [product, Polynomial.map_prod] using split
  exact (splits_prod_iff
    (fun j _ => ((monic j).map (algebraMap R C)).ne_zero)).mp all j
      (Finset.mem_univ j)

/-- All branch-reducing sections in a finite horizontal divisor move
over the same explicit finite complete splitting field. Every
replacement section has unit ordinate. -/
theorem finite_complete_branch_family {ι : Type*} [Fintype ι]
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u v : ι → R) (relations : ∀ j, (v j) ^ 2 = P.eval (u j))
    (ordinates : ∀ j, IsLocalRing.residue R (v j) = 0) :
    ∃ Q : ι → R[X],
      (∀ j, (Q j).Monic ∧ (Q j).natDegree = 4 ∧
        P - (X + C (v j - u j)) ^ 2 = (X - C (u j)) * Q j) ∧
      let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let inc := algebraMap R C
      let Pc := P.map inc
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∃ (u' v' : ι → Fin 4 → C) (z : ι → doubleCover (Pc.map f)),
          (∀ j l, (v' j l) ^ 2 = Pc.eval (u' j l)) ∧
          (∀ j l, IsUnit (v' j l)) ∧ (∀ j, z j ≠ 0) ∧
          ∀ j, pointIdeal (Pc.map f) (f (inc (u j))) (f (inc (v j))) *
            (∏ l : Fin 4, pointIdeal (Pc.map f) (f (u' j l)) (f (v' j l))) =
              Ideal.span {z j} := by
  classical
  choose Q quartic_monic quartic_degree factor using fun j =>
    branch_line_quartic P monic degree (u j) (v j) (relations j)
  refine ⟨Q, fun j => ⟨quartic_monic j, quartic_degree j, factor j⟩, ?_⟩
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  let inc := algebraMap R C
  let Pc := P.map inc
  obtain ⟨dvr, fraction, complete, finite, split⟩ :=
    finite_complete_polynomial_family R K Q quartic_monic
  have : IsDiscreteValuationRing C := dvr
  have : IsFractionRing C L := fraction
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
  have ordinate_c (j : ι) : q (inc (v j)) = 0 := by
    change (q.comp inc) (v j) = 0
    rw [commute]
    simp [ordinates j]
  have relation_c (j : ι) : (inc (v j)) ^ 2 = Pc.eval (inc (u j)) := by
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc (relations j)
  have factor_c (j : ι) : Pc - (X + Polynomial.C (inc (v j) - inc (u j))) ^ 2 =
      (X - Polynomial.C (inc (u j))) * (Q j).map inc := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, map_X, map_C, map_sub] using
        congrArg (Polynomial.map inc) (factor j)
  have moves (j : ι) := move_branch_point_given_split q (algebraMap C L)
    (IsFractionRing.injective C L) Pc ((Q j).map inc) (inc (u j)) (inc (v j))
    (relation_c j) model_c (ordinate_c j) ((quartic_monic j).map inc)
    (((quartic_monic j).natDegree_map inc).trans (quartic_degree j))
    (split j) (factor_c j)
  choose roots z points units _distinct nonzero principal using moves
  refine ⟨dvr, fraction, complete, finite,
    roots, (fun j l => inc (v j) + roots j l - inc (u j)), z,
    points, units, nonzero, principal⟩

#print axioms finite_complete_polynomial_family
#print axioms finite_complete_branch_family

end
end BealCM.FiveFibre.GeometricOdd
