import FiveClosedPrincipalBaseChange
import FiveGaloisResidueSupport

open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen InertiaSupport

/-- The actual finite normal closure preserves closed point-product principality
over the residue field of its actual complete integral order. -/
theorem normal_closure_closed_point_principality
    {R K F L C ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [CharZero K] [Field F] [CharZero F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [FiniteDimensional K L]
    [Algebra R F] [IsFractionRing R F] [Algebra R L] [IsScalarTower R F L]
    [CommRing C] [IsDomain C] [IsLocalRing C]
    [Algebra R C] [Algebra C L] [IsScalarTower R C L]
    [IsFractionRing C L] [Algebra.IsIntegral R C] [Fintype ι]
    (u v : ι → IsLocalRing.ResidueField C)
    (principal :
      ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField C))
        (u index) (v index)).map
          (closedCurveMap (IsLocalRing.ResidueField C))).IsPrincipal) :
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
          (∀ coefficient : C, algebraMap D G (inclusion coefficient) =
            algebraMap C G coefficient) ∧
          ∃ is_local : IsLocalHom inclusion.toRingHom, letI := is_local
            ((∏ index, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField D))
              (IsLocalRing.ResidueField.map inclusion.toRingHom (u index))
              (IsLocalRing.ResidueField.map inclusion.toRingHom (v index))).map
                (closedCurveMap (IsLocalRing.ResidueField D))).IsPrincipal := by
  let closure := AlgebraicClosure L
  let : Algebra K closure := ((algebraMap L closure).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L closure := IsScalarTower.of_algebraMap_eq' rfl
  let G := IntermediateField.normalClosure K L closure
  let : Algebra R G := ((algebraMap L G).comp (algebraMap R L)).toAlgebra
  let : Algebra C G := ((algebraMap L G).comp (algebraMap C L)).toAlgebra
  let D := integralClosure R G
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField C)
  let reduction : C →+* Ω :=
    (algebraMap (IsLocalRing.ResidueField C) Ω).comp (IsLocalRing.residue C)
  have : IsLocalHom reduction := inferInstance
  obtain ⟨finite_ground, galois, dvr, result⟩ :=
    normal_closure_complete_reduction (R := R) (K := K) (F := F) (L := L)
      reduction (∅ : Finset Ω) (by simp)
  have : IsDiscreteValuationRing D := dvr
  obtain ⟨fraction, complete, finite_order, inclusion, injective, in_field,
    extended, local_extended, compatible, _⟩ := result
  have : IsLocalHom extended := local_extended
  have : IsLocalHom (extended.comp inclusion.toRingHom) := by
    rw [compatible]
    infer_instance
  have is_local : IsLocalHom inclusion.toRingHom :=
    isLocalHom_of_comp inclusion.toRingHom extended
  exact ⟨finite_ground, galois, dvr, fraction, complete, finite_order,
    inclusion, injective, in_field, is_local,
    closed_point_product_principal_basechange
      (IsLocalRing.ResidueField.map inclusion.toRingHom) u v principal⟩

#print axioms normal_closure_closed_point_principality

end
end BealCM.FiveFibre.GeometricOdd
