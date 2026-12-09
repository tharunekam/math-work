import FiveGoodFamilyBaseChange
import FiveGaloisResidueSupport
import FivePointProductBaseChange

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower InertiaSupport

/-- Enlarge an actual good affine torsion family to the normal closure
over the original Galois ground field. The fraction field of the
complete coefficient DVR is a separate field in the tower. The chosen
geometric embedding and the full residue reduction both extend. -/
theorem normal_closure_good_family
    {R K F L C Ωg Ωc : Type*}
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
    (family : GoodPointFamily (P.map (algebraMap R C))) (p : ℕ)
    (power :
      ((∏ j, pointIdeal ((P.map (algebraMap R C)).map (algebraMap C L))
        (algebraMap C L (family.abscissae j))
        (algebraMap C L (family.ordinates j))) ^ p).IsPrincipal)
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
              let transported := GoodPointFamily.baseChange P inclusion family
              let PG := (P.map (algebraMap R D)).map (algebraMap D G)
              let PΩ := ((P.map (algebraMap R C)).map (algebraMap C L)).map
                embedding.toRingHom
              ((∏ j, pointIdeal PG
                (algebraMap D G (transported.abscissae j))
                (algebraMap D G (transported.ordinates j))) ^ p).IsPrincipal ∧
              PG.map extended_embedding.toRingHom = PΩ ∧
              pointProductClass PΩ
                (fun j => embedding (algebraMap C L (family.abscissae j)))
                (fun j => embedding (algebraMap C L (family.ordinates j))) =
              pointProductClass PΩ
                (fun j => extended_embedding (algebraMap D G (transported.abscissae j)))
                (fun j => extended_embedding (algebraMap D G (transported.ordinates j))) := by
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
  let transported := GoodPointFamily.baseChange P inclusion family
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
  have inherited_power :
      ((∏ j, pointIdeal PG
        (algebraMap D G (transported.abscissae j))
        (algebraMap D G (transported.ordinates j))) ^ p).IsPrincipal := by
    have result := point_product_affine_power_basechange (algebraMap L G)
      PL PG generic_polynomial
      (fun j => algebraMap C L (family.abscissae j))
      (fun j => algebraMap C L (family.ordinates j)) p power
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
    inherited_power, target_polynomial, ?_⟩
  change pointProductClass PΩ
      (fun j => embedding (algebraMap C L (family.abscissae j)))
      (fun j => embedding (algebraMap C L (family.ordinates j))) =
    pointProductClass PΩ
      (fun j => extended_embedding
        (algebraMap D G (inclusion (family.abscissae j))))
      (fun j => extended_embedding
        (algebraMap D G (inclusion (family.ordinates j))))
  simp only [geometric_coordinates]

#print axioms normal_closure_good_family

end
end BealCM.FiveFibre.GeometricOdd
