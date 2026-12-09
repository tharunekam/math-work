import FiveRegisteredCoefficientData
import FiveNormalizedSupportInertia

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Both registered generators lift on the same finite Galois support
field and the same complete integral model. Their reductions are the
identity on every coefficient in its residue field. -/
theorem registered_support_pair (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1) :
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
          ∃ (T Q : E ≃ₐ[ℚ_[5]] E) (TB QB : B ≃+* B),
            (∀ b : B, T (algebraMap B E b) = algebraMap B E (TB b)) ∧
            (∀ b : B, Q (algebraMap B E b) = algebraMap B E (QB b)) ∧
            (∀ x : A, TB (algebraMap S B (algebraMap A S x)) =
              algebraMap S B (algebraMap A S (wildAutomorphism a x))) ∧
            (∀ x : A, QB (algebraMap S B (algebraMap A S x)) =
              algebraMap S B (algebraMap A S (tameAutomorphism a i hi x))) ∧
            (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (TB b) =
              Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
            (∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (QB b) =
              Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b) ∧
            ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ T ^ m = 1 ∧ Q ^ n = 1 := by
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
  obtain ⟨groundAlgebra, tower, finite, dvr, fraction, finiteModule, complete,
    ⟨residue⟩, T₀, Q₀, _, wild, tame⟩ := registered_complete_coefficient_data y hc i hi
  letI : Algebra ℚ_[5] F := groundAlgebra
  haveI : IsScalarTower ℤ_[5] ℚ_[5] F := tower
  haveI : FiniteDimensional ℚ_[5] F := finite
  haveI : IsDiscreteValuationRing S := dvr
  haveI : IsFractionRing S F := fraction
  haveI : Module.Finite A S := finiteModule
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal S) S := complete
  have wild_base (r : ℤ_[5]) :
      wildAutomorphism a (algebraMap ℤ_[5] A r) = algebraMap ℤ_[5] A r := by
    simpa only [binary_algebraMap] using binaryWild_constant a r
  have tame_base (r : ℤ_[5]) :
      tameAutomorphism a i hi (algebraMap ℤ_[5] A r) = algebraMap ℤ_[5] A r := by
    simpa only [binary_algebraMap] using binaryTame_constant a i hi r
  refine ⟨groundAlgebra, tower, finite, ?_⟩
  intro E field algebraFE algebraKE scalarTower finiteE galoisE
  letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  let B := integralClosure S E
  obtain ⟨dvrB, fractionB, completeB, T, TB, integralT, originalT, residueT,
    m, positiveT, orderT⟩ :=
      InertiaSupport.normalized_support_inertia_lift ℤ_[5] A ℚ_[5] F E S
        residue (wildAutomorphism a) T₀ wild_base wild
  haveI : IsDiscreteValuationRing B := dvrB
  obtain ⟨_, _, _, Q, QB, integralQ, originalQ, residueQ,
    n, positiveQ, orderQ⟩ :=
      InertiaSupport.normalized_support_inertia_lift ℤ_[5] A ℚ_[5] F E S
        residue (tameAutomorphism a i hi) Q₀ tame_base tame
  exact ⟨dvrB, fractionB, completeB, T, Q, TB, QB, integralT, integralQ,
    originalT, originalQ, residueT, residueQ, m, n, positiveT, positiveQ, orderT, orderQ⟩

#print axioms registered_support_pair
end
end BealCM.FiveFibre.IntegralTower
