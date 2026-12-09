import FiveGaloisGoodFamily

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower InertiaSupport

/-- Transport every good affine torsion family over one coefficient
order to one normal closure over the original Galois ground field.
All families retain their individual torsion relations and geometric
classes under the same extended embedding and residue reduction. -/
theorem normal_closure_good_families
    {R K F L C Ωg Ωc ν : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [CharZero K] [Field F] [CharZero F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [FiniteDimensional K L]
    [Algebra R F] [IsFractionRing R F] [Algebra R L] [IsScalarTower R F L]
    [CommRing C] [IsDomain C] [IsLocalRing C]
    [Algebra R C] [Algebra C L] [IsScalarTower R C L]
    [IsFractionRing C L] [Algebra.IsIntegral R C]
    [Field Ωg] [Algebra K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [IsAlgClosed Ωc]
    (P : R[X]) (embedding : L →ₐ[K] Ωg)
    [IsDedekindDomain (doubleCover
      (((P.map (algebraMap R C)).map (algebraMap C L)).map embedding.toRingHom))]
    (families : ν → GoodPointFamily (P.map (algebraMap R C)))
    (exponent : ν → ℕ)
    (power : ∀ j,
      ((∏ i, pointIdeal ((P.map (algebraMap R C)).map (algebraMap C L))
        (algebraMap C L ((families j).abscissae i))
        (algebraMap C L ((families j).ordinates i))) ^ exponent j).IsPrincipal)
    (reduction : C →+* Ωc) [IsLocalHom reduction] :
    let closure := AlgebraicClosure L
    letI : Algebra K closure := ((algebraMap L closure).comp (algebraMap K L)).toAlgebra
    letI : IsScalarTower K L closure := IsScalarTower.of_algebraMap_eq' rfl
    let G := IntermediateField.normalClosure K L closure
    letI : Algebra R G := ((algebraMap L G).comp (algebraMap R L)).toAlgebra
    letI : Algebra C G := ((algebraMap L G).comp (algebraMap C L)).toAlgebra
    let D := integralClosure R G
    FiniteDimensional K G ∧ IsGalois K G ∧
      ∃ dvr : IsDiscreteValuationRing D, letI := dvr
        IsFractionRing D G ∧ IsAdicComplete (IsLocalRing.maximalIdeal D) D ∧
        Module.Finite R D ∧
        ∃ inclusion : C →ₐ[R] D, Function.Injective inclusion ∧
          (∀ c : C, algebraMap D G (inclusion c) = algebraMap C G c) ∧
          ∃ extended_reduction : D →+* Ωc, IsLocalHom extended_reduction ∧
            extended_reduction.comp inclusion.toRingHom = reduction ∧
            ∃ extended_embedding : G →ₐ[K] Ωg,
              (∀ z : L, extended_embedding (algebraMap L G z) = embedding z) ∧
              let PG := (P.map (algebraMap R D)).map (algebraMap D G)
              let PΩ := ((P.map (algebraMap R C)).map (algebraMap C L)).map
                embedding.toRingHom
              PG.map extended_embedding.toRingHom = PΩ ∧
              ∀ j, let transported := GoodPointFamily.baseChange P inclusion (families j)
                ((∏ i, pointIdeal PG
                  (algebraMap D G (transported.abscissae i))
                  (algebraMap D G (transported.ordinates i))) ^ exponent j).IsPrincipal ∧
                pointProductClass PΩ
                  (fun i => embedding (algebraMap C L ((families j).abscissae i)))
                  (fun i => embedding (algebraMap C L ((families j).ordinates i))) =
                pointProductClass PΩ
                  (fun i => extended_embedding (algebraMap D G (transported.abscissae i)))
                  (fun i => extended_embedding (algebraMap D G (transported.ordinates i))) := by
  let closure := AlgebraicClosure L
  let : Algebra K closure := ((algebraMap L closure).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L closure := IsScalarTower.of_algebraMap_eq' rfl
  let G := IntermediateField.normalClosure K L closure
  let : Algebra R G := ((algebraMap L G).comp (algebraMap R L)).toAlgebra
  let : Algebra C G := ((algebraMap L G).comp (algebraMap C L)).toAlgebra
  let D := integralClosure R G
  obtain ⟨finite_ground, galois, dvr, result⟩ :=
    normal_closure_complete_reduction (R := R) (K := K) (F := F) (L := L)
      reduction (∅ : Finset Ωc) (by simp)
  have : FiniteDimensional K G := finite_ground
  have : IsGalois K G := galois
  have : IsDiscreteValuationRing D := dvr
  obtain ⟨fraction, complete, finite_order, inclusion, injective, in_field,
    extended_reduction, local_extended, reduction_compatible, _⟩ := result
  have : FiniteDimensional L G := FiniteDimensional.right K L G
  let : Algebra L Ωg := embedding.toRingHom.toAlgebra
  have : IsScalarTower K L Ωg :=
    IsScalarTower.of_algebraMap_eq (fun z => (embedding.commutes z).symm)
  let over_l : G →ₐ[L] Ωg := IsAlgClosed.lift
  let extended_embedding : G →ₐ[K] Ωg := over_l.restrictScalars K
  have embedding_compatible (z : L) :
      extended_embedding (algebraMap L G z) = embedding z := over_l.commutes z
  let transported (j : ν) := GoodPointFamily.baseChange P inclusion (families j)
  let PC := P.map (algebraMap R C)
  let PL := PC.map (algebraMap C L)
  let PG := (P.map (algebraMap R D)).map (algebraMap D G)
  let PΩ := PL.map embedding.toRingHom
  have generic_coordinates (c : C) :
      algebraMap L G (algebraMap C L c) = algebraMap D G (inclusion c) :=
    (in_field c).symm
  have generic_polynomial : PL.map (algebraMap L G) = PG := by
    dsimp [PL, PC, PG]
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap L G (algebraMap C L (algebraMap R C r)) =
      algebraMap D G (algebraMap R D r)
    rw [generic_coordinates, inclusion.commutes]
  have inherited_power (j : ν) :
      ((∏ i, pointIdeal PG
        (algebraMap D G ((transported j).abscissae i))
        (algebraMap D G ((transported j).ordinates i))) ^ exponent j).IsPrincipal := by
    have result := point_product_affine_power_basechange (algebraMap L G)
      PL PG generic_polynomial
      (fun i => algebraMap C L ((families j).abscissae i))
      (fun i => algebraMap C L ((families j).ordinates i)) (exponent j) (power j)
    simpa only [generic_coordinates] using result
  have target_polynomial : PG.map extended_embedding.toRingHom = PΩ := by
    rw [← generic_polynomial, Polynomial.map_map]
    change PL.map (extended_embedding.toRingHom.comp (algebraMap L G)) =
      PL.map embedding.toRingHom
    congr 1
    apply RingHom.ext
    exact embedding_compatible
  have geometric_coordinates (c : C) :
      extended_embedding (algebraMap D G (inclusion c)) =
        embedding (algebraMap C L c) := by
    rw [← generic_coordinates]
    exact embedding_compatible _
  refine ⟨finite_ground, galois, dvr, fraction, complete, finite_order,
    inclusion, injective, in_field, extended_reduction, local_extended,
    reduction_compatible, extended_embedding, embedding_compatible,
    target_polynomial, ?_⟩
  intro j
  refine ⟨inherited_power j, ?_⟩
  change pointProductClass PΩ
      (fun i => embedding (algebraMap C L ((families j).abscissae i)))
      (fun i => embedding (algebraMap C L ((families j).ordinates i))) =
    pointProductClass PΩ
      (fun i => extended_embedding
        (algebraMap D G (inclusion ((families j).abscissae i))))
      (fun i => extended_embedding
        (algebraMap D G (inclusion ((families j).ordinates i))))
  simp only [geometric_coordinates]

#print axioms normal_closure_good_families

end
end BealCM.FiveFibre.GeometricOdd
