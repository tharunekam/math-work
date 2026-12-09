import FiveFiniteGaloisSupport
import FiveFiniteExtensionComplete

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section
open Normalization

/-- Enlarge the actual finite point field to its finite Galois closure
over the original local base. Its integral closure is a complete DVR
with this Galois field as its genuine fraction field. -/
theorem finite_galois_complete_support_order (R K L : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    let Ω := AlgebraicClosure L
    letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
    letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
    let E := IntermediateField.normalClosure K L Ω
    letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
    let C := integralClosure R E
    FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C E ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
          Module.Finite R C := by
  let Ω := AlgebraicClosure L
  letI : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let E := IntermediateField.normalClosure K L Ω
  obtain ⟨finite, galois⟩ := finite_galois_support (K := K) (L := L)
  haveI : FiniteDimensional K E := finite
  haveI : IsGalois K E := galois
  letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨finite, galois, finite_extension_complete_order R K E⟩

#print axioms finite_galois_complete_support_order
end
end BealCM.FiveFibre.InertiaSupport
