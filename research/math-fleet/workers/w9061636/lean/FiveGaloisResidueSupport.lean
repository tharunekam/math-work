import FiveResidueReductionExtension
import FiveFiniteGaloisSupport
import FiveFiniteExtensionComplete

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open Normalization

/-- The finite normal closure over the original ground field has a complete integral order
and preserves the actual reduction of every previously realized coefficient. -/
theorem normal_closure_complete_reduction
    {R K F L C Ω : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [CharZero K] [Field F] [CharZero F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [FiniteDimensional K L]
    [Algebra R F] [IsFractionRing R F] [Algebra R L] [IsScalarTower R F L]
    [CommRing C] [IsDomain C] [IsLocalRing C]
    [Algebra R C] [Algebra C L] [IsScalarTower R C L]
    [IsFractionRing C L] [Algebra.IsIntegral R C]
    [Field Ω] [IsAlgClosed Ω]
    (reduction : C →+* Ω) [IsLocalHom reduction]
    (coefficients : Finset Ω)
    (realized : ∀ coefficient ∈ coefficients, ∃ lift : C, reduction lift = coefficient) :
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
          ∃ extended : D →+* Ω, IsLocalHom extended ∧
            extended.comp inclusion.toRingHom = reduction ∧
            ∀ coefficient ∈ coefficients, ∃ lift : D, extended lift = coefficient := by
  let closure := AlgebraicClosure L
  let : Algebra K closure := ((algebraMap L closure).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L closure := IsScalarTower.of_algebraMap_eq' rfl
  let G := IntermediateField.normalClosure K L closure
  obtain ⟨finite_ground, galois⟩ := finite_galois_support (K := K) (L := L)
  have : FiniteDimensional K G := finite_ground
  have : IsGalois K G := galois
  let : Algebra F G := ((algebraMap L G).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq (fun coefficient => by
    change algebraMap K G coefficient =
      algebraMap L G (algebraMap F L (algebraMap K F coefficient))
    rw [← IsScalarTower.algebraMap_apply K F L,
      ← IsScalarTower.algebraMap_apply K L G])
  have : FiniteDimensional F G := FiniteDimensional.right K F G
  let : Algebra R G := ((algebraMap L G).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R F G := IsScalarTower.of_algebraMap_eq (fun coefficient => by
    change algebraMap L G (algebraMap R L coefficient) =
      algebraMap L G (algebraMap F L (algebraMap R F coefficient))
    rw [← IsScalarTower.algebraMap_apply R F L])
  let : Algebra C G := ((algebraMap L G).comp (algebraMap C L)).toAlgebra
  have : IsScalarTower R C G := IsScalarTower.of_algebraMap_eq (fun coefficient => by
    change algebraMap L G (algebraMap R L coefficient) =
      algebraMap L G (algebraMap C L (algebraMap R C coefficient))
    rw [← IsScalarTower.algebraMap_apply R C L])
  let D := integralClosure R G
  obtain ⟨dvr, fraction, complete, finite⟩ := finite_extension_complete_order R F G
  have : IsDiscreteValuationRing D := dvr
  have : Module.Finite R D := finite
  have injective : Function.Injective (algebraMap C G) :=
    (algebraMap L G).injective.comp (IsFractionRing.injective C L)
  exact ⟨finite_ground, galois, dvr, fraction, complete, finite,
    integral_order_reduction_extension (R := R) (D := D) (L := G)
      injective reduction coefficients realized⟩

#print axioms normal_closure_complete_reduction

end
end BealCM.FiveFibre.InertiaSupport
