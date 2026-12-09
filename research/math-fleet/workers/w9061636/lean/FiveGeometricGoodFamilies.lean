import FiveGeometricGoodFamily
import FiveFiniteTorsionFamilies
import FiveFiniteGoodFamilies

open Polynomial
open scoped BigOperators nonZeroDivisors

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization CommonOpen

/-- Any finite collection of geometric affine torsion divisors has
individual good representatives in one finite complete coefficient
order. One specified geometric embedding preserves every original
ideal class and each separate full torsion relation. -/
theorem geometric_affine_torsion_good_families {R K Ω ν : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    [Fintype ν] (ι : ν → Type*) [∀ j, Fintype (ι j)]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (x y : ∀ j, ι j → Ω)
    (points : ∀ j i, (y j i) ^ 2 =
      ((P.map (algebraMap R K)).map (algebraMap K Ω)).eval (x j i))
    (exponent : ν → ℕ)
    (power : ∀ j,
      ((∏ i, pointIdeal ((P.map (algebraMap R K)).map (algebraMap K Ω))
        (x j i) (y j i)) ^ exponent j).IsPrincipal) :
    let PΩ := (P.map (algebraMap R K)).map (algebraMap K Ω)
    letI := geometric_split_model_dedekind (K := K) (Ω := Ω) P model roots factor
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
      let B := integralClosure R F
      ∃ Q : Sigma ι → B[X], (∀ j, (Q j).Monic) ∧
        let L := ((∏ j, Q j).map (algebraMap B F)).SplittingField
        letI : Algebra B L := ((algebraMap F L).comp (algebraMap B F)).toAlgebra
        letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
        let C := integralClosure B L
        letI : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
        let PC := P.map (algebraMap R C)
        ∃ dvr : IsDiscreteValuationRing C, letI := dvr
          IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
          Module.Finite R C ∧ FaithfulSMul R C ∧ FiniteDimensional K L ∧
          (∀ r : R, algebraMap C L (algebraMap R C r) =
            algebraMap K L (algebraMap R K r)) ∧
          ∃ embedding : L →ₐ[K] Ω,
            (PC.map (algebraMap C L)).map embedding.toRingHom = PΩ ∧
            ∀ j, ∃ family : GoodPointFamily PC,
              ((∏ i, pointIdeal (PC.map (algebraMap C L))
                (algebraMap C L (family.abscissae i))
                (algebraMap C L (family.ordinates i))) ^ exponent j).IsPrincipal ∧
              pointProductClass PΩ (x j) (y j) =
                pointProductClass PΩ
                  (fun i => embedding (algebraMap C L (family.abscissae i)))
                  (fun i => embedding (algebraMap C L (family.ordinates i))) := by
  classical
  have : IsDedekindDomain
      (doubleCover ((P.map (algebraMap R K)).map (algebraMap K Ω))) :=
    geometric_split_model_dedekind (K := K) (Ω := Ω) P model roots factor
  let PK := P.map (algebraMap R K)
  let PΩ := PK.map (algebraMap K Ω)
  obtain ⟨F, finite, x', y', abscissae, ordinates, point_relations, finite_power⟩ :=
    finite_geometric_affine_torsion_families ι PK x y points exponent power
  have : FiniteDimensional K F := finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure R F
  obtain ⟨dvr_b, result_b⟩ := finite_extension_complete_order R K F
  have : IsDiscreteValuationRing B := dvr_b
  obtain ⟨fraction_b, complete_b, finite_b⟩ := result_b
  have : IsFractionRing B F := fraction_b
  have : IsAdicComplete (IsLocalRing.maximalIdeal B) B := complete_b
  have : Module.Finite R B := finite_b
  have : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R F
  have : FaithfulSMul R B := inferInstance
  let inc := algebraMap R B
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField B) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  let PB := P.map inc
  have model_b : PB.map (IsLocalRing.residue B) = X ^ 5 - X := by
    have commute : (IsLocalRing.residue B).comp inc =
        residue_map.comp (IsLocalRing.residue R) :=
      (IsLocalRing.ResidueField.map_comp_residue inc).symm
    dsimp [PB]
    rw [Polynomial.map_map, commute, ← Polynomial.map_map, model]
    simp
  have polynomial_f : PB.map (algebraMap B F) = PK.map (algebraMap K F) := by
    dsimp [PB, PK, inc]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap B F (algebraMap R B r) = algebraMap K F (algebraMap R K r)
    rw [← IsScalarTower.algebraMap_apply R B F,
      ← IsScalarTower.algebraMap_apply R K F]
  have factor_b : PB = ∏ j : Fin 5, X - Polynomial.C (inc (roots j)) := by
    simp only [PB, factor, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have points_b (j : ν) (i : ι j) :
      (y' j i) ^ 2 = (PB.map (algebraMap B F)).eval (x' j i) := by
    rw [polynomial_f]
    exact point_relations j i
  have power_b (j : ν) :
      ((∏ i, pointIdeal (PB.map (algebraMap B F)) (x' j i) (y' j i)) ^
        exponent j).IsPrincipal := by
    rw [polynomial_f]
    exact finite_power j
  obtain ⟨Q, qmonic, result⟩ := finite_affine_torsion_good_families
    ι PB (monic.map inc) ((monic.natDegree_map inc).trans degree) model_b
    (fun j => inc (roots j)) factor_b x' y' points_b exponent power_b
  let L := ((∏ j, Q j).map (algebraMap B F)).SplittingField
  let : Algebra B L := ((algebraMap F L).comp (algebraMap B F)).toAlgebra
  have : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let C := integralClosure B L
  let : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let PC := P.map (algebraMap R C)
  let PL := (PB.map (algebraMap B C)).map (algebraMap C L)
  obtain ⟨dvr, result⟩ := result
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨fraction, complete, finite_c, good_families⟩ := result
  have : IsFractionRing C L := fraction
  have : Module.Finite B C := finite_c
  have : Module.Finite R C := Module.Finite.trans B C
  have : FiniteDimensional K L := Module.Finite.trans F L
  have : Module.IsTorsionFree B L := Module.IsTorsionFree.trans_faithfulSMul B F L
  have : Module.IsTorsionFree B C := IsIntegralClosure.isTorsionFree B L
  have : Module.IsTorsionFree R C := Module.IsTorsionFree.trans_faithfulSMul R B C
  have : FaithfulSMul R C := inferInstance
  have integral_polynomial : PB.map (algebraMap B C) = PC := by
    dsimp [PB, PC, inc]
    rw [Polynomial.map_map]
    rfl
  have coefficient_commute (r : R) :
      algebraMap C L (algebraMap R C r) = algebraMap K L (algebraMap R K r) := by
    change algebraMap C L (algebraMap B C (algebraMap R B r)) =
      algebraMap F L (algebraMap K F (algebraMap R K r))
    rw [← IsScalarTower.algebraMap_apply B C L]
    change algebraMap F L (algebraMap B F (algebraMap R B r)) = _
    rw [← IsScalarTower.algebraMap_apply R B F,
      ← IsScalarTower.algebraMap_apply R K F]
  let over_f : L →ₐ[F] Ω := IsAlgClosed.lift
  let embedding : L →ₐ[K] Ω := over_f.restrictScalars K
  have polynomial_l : (PK.map (algebraMap K F)).map (algebraMap F L) = PL := by
    rw [← polynomial_f]
    dsimp [PL]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro z
    change algebraMap F L (algebraMap B F z) = algebraMap C L (algebraMap B C z)
    rw [← IsScalarTower.algebraMap_apply B F L,
      ← IsScalarTower.algebraMap_apply B C L]
  have target_polynomial : PL.map embedding.toRingHom = PΩ := by
    rw [← polynomial_l, Polynomial.map_map, Polynomial.map_map]
    change PK.map (embedding.toRingHom.comp (algebraMap K L)) = PK.map (algebraMap K Ω)
    congr 1
    apply RingHom.ext
    intro z
    exact embedding.commutes z
  have mapped_abscissa (j : ν) (i : ι j) :
      embedding (algebraMap F L (x' j i)) = x j i := by
    change over_f (algebraMap F L (x' j i)) = x j i
    rw [over_f.commutes]
    exact abscissae j i
  have mapped_ordinate (j : ν) (i : ι j) :
      embedding (algebraMap F L (y' j i)) = y j i := by
    change over_f (algebraMap F L (y' j i)) = y j i
    rw [over_f.commutes]
    exact ordinates j i
  let changeCoefficients := doubleCoverMap embedding.toRingHom PL PΩ target_polynomial
  have injective : Function.Injective changeCoefficients :=
    double_cover_map_injective embedding.toRingHom embedding.injective PL PΩ target_polynomial
  refine ⟨F, finite, Q, qmonic, dvr, fraction, complete,
    inferInstance, inferInstance, inferInstance, coefficient_commute,
    embedding, ?_, ?_⟩
  · simpa only [PL, integral_polynomial] using target_polynomial
  · intro j
    obtain ⟨old_family, a, b, a_nonzero, b_nonzero, relation, good_power⟩ :=
      good_families j
    let family : GoodPointFamily PC :=
      { count := old_family.count
        abscissae := old_family.abscissae
        ordinates := old_family.ordinates
        onCurve := fun i => by
          simpa only [integral_polynomial] using old_family.onCurve i
        ordinateUnit := old_family.ordinateUnit }
    let original := ∏ i, pointIdeal PΩ (x j i) (y j i)
    let representative := ∏ i : Fin family.count, pointIdeal PΩ
      (embedding (algebraMap C L (family.abscissae i)))
      (embedding (algebraMap C L (family.ordinates i)))
    have scaling :
        original * Ideal.span {changeCoefficients a} =
          representative * Ideal.span {changeCoefficients b} := by
      have mapped := congrArg (Ideal.map changeCoefficients) relation
      simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton,
        point_product_basechange, mapped_abscissa, mapped_ordinate] using mapped
    have original_nonzero : original ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => point_ideal_nonzero PΩ _ _)
    have representative_nonzero : representative ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => point_ideal_nonzero PΩ _ _)
    refine ⟨family, ?_, ?_⟩
    · simpa only [integral_polynomial] using good_power
    · exact class_eq_of_principal_scaling
        ⟨original, mem_nonZeroDivisors_iff_ne_zero.mpr original_nonzero⟩
        ⟨representative, mem_nonZeroDivisors_iff_ne_zero.mpr representative_nonzero⟩
        (changeCoefficients a) (changeCoefficients b)
        (fun zero => a_nonzero (injective (by simpa only [map_zero] using zero)))
        (fun zero => b_nonzero (injective (by simpa only [map_zero] using zero)))
        scaling

#print axioms geometric_affine_torsion_good_families

end
end BealCM.FiveFibre.GeometricOdd
