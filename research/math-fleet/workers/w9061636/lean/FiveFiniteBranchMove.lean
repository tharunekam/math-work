import FiveIntegralSplitting
import FiveMoveBranchPoints
import Mathlib.Algebra.CharP.Algebra

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- The splitting extension needed by the branch-point move is finite,
complete, and explicitly the integral closure in the quartic splitting
field. Its four replacement points have unit ordinates and an actual
principal divisor relation over that field. -/
theorem finite_complete_branch_move (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P Q : R[X]) (u v : R) (relation : v ^ 2 = P.eval u)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (ordinate : IsLocalRing.residue R v = 0)
    (monic : Q.Monic) (degree : Q.natDegree = 4)
    (factor : P - (X + C (v - u)) ^ 2 = (X - C u) * Q) :
    let L := (Q.map (algebraMap R K)).SplittingField
    letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R L
    let Pc := P.map (algebraMap R C)
    let uc := algebraMap R C u
    let vc := algebraMap R C v
    let f := algebraMap C L
    ∃ dvr : IsDiscreteValuationRing C, letI := dvr
      IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite R C ∧
      ∃ (r : Fin 4 → C) (z : doubleCover (Pc.map f)),
        (∀ j, (vc + r j - uc) ^ 2 = Pc.eval (r j)) ∧
        (∀ j, IsUnit (vc + r j - uc)) ∧
        Function.Injective (fun j => IsLocalRing.residue C (r j)) ∧ z ≠ 0 ∧
        pointIdeal (Pc.map f) (f uc) (f vc) *
          (∏ j : Fin 4, pointIdeal (Pc.map f) (f (r j)) (f (vc + r j - uc))) =
            Ideal.span {z} := by
  let L := (Q.map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  let inc := algebraMap R C
  let Pc := P.map inc
  let Qc := Q.map inc
  obtain ⟨dvr, fraction, complete, finite, split⟩ := finite_complete_splitting_order R K Q monic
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
  have ordinate_c : q (inc v) = 0 := by
    change (q.comp inc) v = 0
    rw [commute]
    simp [ordinate]
  have relation_c : (inc v) ^ 2 = Pc.eval (inc u) := by
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc relation
  have factor_c : Pc - (X + Polynomial.C (inc v - inc u)) ^ 2 = (X - Polynomial.C (inc u)) * Qc := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, map_X, map_C, map_sub] using congrArg (Polynomial.map inc) factor
  refine ⟨dvr, complete, finite, ?_⟩
  exact move_branch_point_given_split q (algebraMap C L) (IsFractionRing.injective C L)
    Pc Qc (inc u) (inc v) relation_c model_c ordinate_c (monic.map inc)
    ((monic.natDegree_map inc).trans degree) split factor_c

#print axioms finite_complete_branch_move
end
end BealCM.FiveFibre.GeometricOdd
