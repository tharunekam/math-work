import FiveRegisteredCoefficientData
import FiveNormalizedSupportInertia

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every specified base-fixing automorphism of the registered radical
order lifts to actual inertia on a finite Galois support field. All
normalization, completeness, residue, and scalar-field data are derived
from the registered congruences. -/
theorem registered_support_automorphism (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (σ : BinaryRing (-12 * (y : ℤ_[5])) ≃+* BinaryRing (-12 * (y : ℤ_[5])))
    (fixed : ∀ r : ℤ_[5], σ (constant (-12 * (y : ℤ_[5])) r) =
      constant (-12 * (y : ℤ_[5])) r) :
    let a := -12 * (y : ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    letI : Algebra ℤ_[5] F :=
      ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
    let f := algebraMap A F
    let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
    let S := Algebra.adjoin A ({π} : Set F)
    ∃ groundAlgebra : Algebra ℚ_[5] F, letI := groundAlgebra
      IsScalarTower ℤ_[5] ℚ_[5] F ∧ FiniteDimensional ℚ_[5] F ∧
      ∀ (E : Type*) [Field E] [Algebra F E] [Algebra ℚ_[5] E]
        [IsScalarTower ℚ_[5] F E] [FiniteDimensional ℚ_[5] E] [IsGalois ℚ_[5] E],
        letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
        let B := integralClosure S E
        ∃ dvr : IsDiscreteValuationRing B, letI := dvr
          IsFractionRing B E ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
          ∃ ρ : E ≃ₐ[ℚ_[5]] E, ∃ ρB : B ≃+* B,
            (∀ b : B, ρ (algebraMap B E b) = algebraMap B E (ρB b)) ∧
            (∀ x : A, ρB (algebraMap S B (algebraMap A S x)) =
              algebraMap S B (algebraMap A S (σ x))) ∧
            (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρB b) =
              Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
            ∃ d : ℕ, 0 < d ∧ ρ ^ d = 1 := by
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  letI : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  haveI : IsScalarTower ℤ_[5] A F := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite ℤ_[5] A := binary_finite a
  let f := algebraMap A F
  let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  obtain ⟨groundAlgebra, tower, finite⟩ := registered_fraction_field_data y hc
  letI : Algebra ℚ_[5] F := groundAlgebra
  haveI : IsScalarTower ℤ_[5] ℚ_[5] F := tower
  haveI : FiniteDimensional ℚ_[5] F := finite
  obtain ⟨dvr, fraction, finiteModule, complete, ⟨residue⟩⟩ :=
    registered_complete_maximal_order y hc
  haveI : IsDiscreteValuationRing S := dvr
  haveI : IsFractionRing S F := fraction
  haveI : Module.Finite A S := finiteModule
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal S) S := complete
  have normalized := Normalization.normalized_eq_integralClosure S
  let τ : S ≃+* S := Normalization.continueAutomorphism S normalized σ
  have on_order (x : A) : τ (algebraMap A S x) = algebraMap A S (σ x) := by
    apply Subtype.ext
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap σ x
  have on_base (r : ℤ_[5]) : σ (algebraMap ℤ_[5] A r) = algebraMap ℤ_[5] A r := by
    simpa only [binary_algebraMap] using fixed r
  refine ⟨groundAlgebra, tower, finite, ?_⟩
  intro E field algebraFE algebraKE scalarTower finiteE galoisE
  exact InertiaSupport.normalized_support_inertia_lift ℤ_[5] A ℚ_[5] F E S
    residue σ τ on_base on_order

#print axioms registered_support_automorphism
end
end BealCM.FiveFibre.IntegralTower
