import FiveIntegralPointCoordinates
import FiveFiniteBranchFamily
import FiveDoubleCoverBaseChange
import FiveBranchOpenSpecialization

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Every nonintegral generic point has a positive good horizontal
representative over one actual finite complete extension. Two explicit
nonzero principal scalars witness the equality of ideal classes. -/
theorem nonintegral_point_good_support_with_open_reduction {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (x y : K) (point : y ^ 2 = (P.map (algebraMap R K)).eval x)
    (outside : ¬ IsLocalization.IsInteger R x) :
    ∃ Q : Fin 5 → R[X], (∀ j, (Q j).Monic ∧ (Q j).natDegree = 4) ∧
      let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let Pc := P.map (algebraMap R C)
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∃ (u v : Fin 5 → Fin 4 → C) (a b : doubleCover (Pc.map f)),
          (∀ j l, (v j l) ^ 2 = Pc.eval (u j l)) ∧
          (∀ j l, IsUnit (v j l)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          pointIdeal (Pc.map f) (algebraMap K L x) (algebraMap K L y) *
            Ideal.span {a} =
          (∏ j : Fin 5, ∏ l : Fin 4,
            pointIdeal (Pc.map f) (f (u j l)) (f (v j l))) * Ideal.span {b} ∧
          ∀ (S : Type*) [CommRing S]
            (g : doubleCover (Pc.map (IsLocalRing.residue C)) →+* S),
            IsUnit (g (ycoord (Pc.map (IsLocalRing.residue C)))) →
            ((∏ j : Fin 5, ∏ l : Fin 4,
              pointIdeal (Pc.map (IsLocalRing.residue C))
                (IsLocalRing.residue C (u j l))
                (IsLocalRing.residue C (v j l))).map g).IsPrincipal := by
  classical
  obtain ⟨U, V, z₀, points, ordinates, z₀_nonzero, initial⟩ :=
    nonintegral_point_branch_sections P monic degree model x y point outside
  obtain ⟨Q, quartics, dvr, fraction, complete, finite,
    u, v, z, good_points, good_units, z_nonzero, moved_points⟩ :=
    finite_complete_branch_family R K P monic degree model U V points ordinates
  refine ⟨Q, fun j => ⟨(quartics j).1, (quartics j).2.1⟩, ?_⟩
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  have : IsDiscreteValuationRing C := dvr
  have : IsFractionRing C L := fraction
  let inc := algebraMap R C
  let f := algebraMap C L
  let Pc := P.map inc
  let PK := P.map (algebraMap R K)
  let PL := Pc.map f
  have : Module.Finite R C := finite
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R L
  have : IsLocalHom inc := inferInstance
  let q := IsLocalRing.residue C
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField C) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  have residue_commute : q.comp inc =
      residue_map.comp (IsLocalRing.residue R) :=
    (IsLocalRing.ResidueField.map_comp_residue inc).symm
  have model_c : Pc.map q = X ^ 5 - X := by
    dsimp [Pc]
    rw [Polynomial.map_map, residue_commute, ← Polynomial.map_map, model]
    simp
  have branch_points (j : Fin 5) : (inc (V j)) ^ 2 = Pc.eval (inc (U j)) := by
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc (points j)
  have branch_ordinates (j : Fin 5) : q (inc (V j)) = 0 := by
    change (q.comp inc) (V j) = 0
    rw [residue_commute]
    simp [ordinates j]
  have degreeL : PL.natDegree = 5 :=
    ((monic.map inc).natDegree_map f).trans ((monic.natDegree_map inc).trans degree)
  have : IsDomain (doubleCover PL) := odd_chart_domain PL degreeL
  have polynomial : PK.map (algebraMap K L) = PL := by
    dsimp [PK, PL, Pc]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap K L (algebraMap R K r) = algebraMap C L (algebraMap R C r)
    rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R C L]
  let basechange := doubleCoverMap (algebraMap K L) PK PL polynomial
  have injective : Function.Injective basechange :=
    double_cover_map_injective (algebraMap K L) (algebraMap K L).injective PK PL polynomial
  have constants (r : R) : algebraMap K L (algebraMap R K r) = f (inc r) := by
    change algebraMap K L (algebraMap R K r) = algebraMap C L (algebraMap R C r)
    rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R C L]
  have mapped_point (s t : K) :
      (pointIdeal PK s t).map basechange =
        pointIdeal PL (algebraMap K L s) (algebraMap K L t) :=
    point_ideal_basechange (algebraMap K L) PK PL polynomial s t
  have branch_product :
      (∏ j : Fin 5, pointIdeal PK (algebraMap R K (U j)) (algebraMap R K (V j))).map
        basechange =
      ∏ j : Fin 5, pointIdeal PL (f (inc (U j))) (f (inc (V j))) := by
    change (Ideal.mapHom basechange)
      (∏ j : Fin 5, pointIdeal PK (algebraMap R K (U j)) (algebraMap R K (V j))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [mapped_point, constants, constants]
  have initial_mapped :
      pointIdeal PL (algebraMap K L x) (algebraMap K L y) *
        (∏ j : Fin 5, pointIdeal PL (f (inc (U j))) (f (inc (V j)))) =
      Ideal.span {basechange z₀} := by
    have mapped := congrArg (Ideal.map basechange) initial
    simpa only [Ideal.map_mul, mapped_point, branch_product,
      Ideal.map_span, Set.image_singleton] using mapped
  have moved_product :
      (∏ j : Fin 5, pointIdeal PL (f (inc (U j))) (f (inc (V j)))) *
        (∏ j : Fin 5, ∏ l : Fin 4, pointIdeal PL (f (u j l)) (f (v j l))) =
      Ideal.span {∏ j : Fin 5, z j} := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [moved_points]
    rw [Ideal.prod_span_singleton]
  refine ⟨dvr, fraction, complete, finite, u, v, ∏ j : Fin 5, z j, basechange z₀,
    good_points, good_units, Finset.prod_ne_zero_iff.mpr (fun j _ => z_nonzero j),
    ?_, ?_, ?_⟩
  · intro zero
    exact z₀_nonzero (injective (by simpa only [map_zero] using zero))
  · rw [← moved_product, ← mul_assoc, initial_mapped, mul_comm]
  · intro S _ g ordinate_unit
    exact branch_family_replacement_open (K := L) Pc (monic.map inc)
      ((monic.natDegree_map inc).trans degree) model_c
      (fun j => inc (U j)) (fun j => inc (V j)) branch_points branch_ordinates
      u v good_points (fun j => ⟨z j, moved_points j⟩) g ordinate_unit

/-- The original good-support interface follows from the construction
that also records closed ordinate-open principality. -/
theorem nonintegral_point_good_support {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (x y : K) (point : y ^ 2 = (P.map (algebraMap R K)).eval x)
    (outside : ¬ IsLocalization.IsInteger R x) :
    ∃ Q : Fin 5 → R[X], (∀ j, (Q j).Monic ∧ (Q j).natDegree = 4) ∧
      let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let Pc := P.map (algebraMap R C)
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∃ (u v : Fin 5 → Fin 4 → C) (a b : doubleCover (Pc.map f)),
          (∀ j l, (v j l) ^ 2 = Pc.eval (u j l)) ∧
          (∀ j l, IsUnit (v j l)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          pointIdeal (Pc.map f) (algebraMap K L x) (algebraMap K L y) *
            Ideal.span {a} =
          (∏ j : Fin 5, ∏ l : Fin 4,
            pointIdeal (Pc.map f) (f (u j l)) (f (v j l))) * Ideal.span {b} := by
  obtain ⟨Q, quartics, dvr, fraction, complete, finite, u, v, a, b,
    points, units, a_nonzero, b_nonzero, relation, _closed⟩ :=
    nonintegral_point_good_support_with_open_reduction
      P monic degree model x y point outside
  exact ⟨Q, quartics, dvr, fraction, complete, finite, u, v, a, b,
    points, units, a_nonzero, b_nonzero, relation⟩

#print axioms nonintegral_point_good_support_with_open_reduction
#print axioms nonintegral_point_good_support

end
end BealCM.FiveFibre.GeometricOdd
