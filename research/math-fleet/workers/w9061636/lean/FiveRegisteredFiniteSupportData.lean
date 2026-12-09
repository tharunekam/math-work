import FiveCompleteSupportReduction
import FiveFiniteResidueField

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open InertiaSupport

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered finite Galois support construction also supplies
the finite residue field required by geometric torsion injectivity. -/
theorem registered_complete_support_finite_data (y : ℤ)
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
          let jA := (algebraMap S B).comp (algebraMap A S)
          let jB := algebraMap B E
          let red := Ideal.Quotient.mk (IsLocalRing.maximalIdeal B)
          IsFractionRing B E ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
          CharP (IsLocalRing.ResidueField B) 5 ∧ Finite (IsLocalRing.ResidueField B) ∧
          Function.Injective jA ∧ Function.Injective jB ∧
          ∃ (T Q : E ≃ₐ[ℚ_[5]] E) (σT σQ : B ≃+* B),
            (∀ b, T (jB b) = jB (σT b)) ∧
            (∀ b, Q (jB b) = jB (σQ b)) ∧
            (∀ x, σT (jA x) = jA (wildAutomorphism a x)) ∧
            (∀ x, σQ (jA x) = jA (tameAutomorphism a i hi x)) ∧
            (∀ b, red (σT b) = red b) ∧ (∀ b, red (σQ b) = red b) ∧
            ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
              T.toRingEquiv ^ m = 1 ∧ Q.toRingEquiv ^ n = 1 := by
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  have : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  let : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  let f := algebraMap A F
  let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  obtain ⟨dvrS, fractionS, _finiteS, _completeS, ⟨residueS⟩⟩ :=
    registered_complete_maximal_order y hc
  have : IsDiscreteValuationRing S := dvrS
  have : IsFractionRing S F := fractionS
  have : Finite (IsLocalRing.ResidueField S) :=
    Finite.of_injective residueS residueS.injective
  obtain ⟨groundAlgebra, tower, finite, support⟩ :=
    registered_complete_support_reduction_data y hc i hi
  let : Algebra ℚ_[5] F := groundAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[5] F).injective
  refine ⟨groundAlgebra, tower, finite, ?_⟩
  intro E field algebraFE algebraKE scalarTower finiteE galoisE
  let : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  have : IsScalarTower S F E := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure S E
  obtain ⟨dvrB, fractionB, completeB, characteristic, injectiveA, injectiveB,
    T, Q, σT, σQ, integralT, integralQ, originalT, originalQ, inertiaT, inertiaQ,
    m, n, positiveT, positiveQ, orderT, orderQ⟩ := support E
  have : IsDiscreteValuationRing B := dvrB
  have : FiniteDimensional F E := FiniteDimensional.right ℚ_[5] F E
  have : Algebra.IsSeparable F E := inferInstance
  have finite_residue : Finite (IsLocalRing.ResidueField B) :=
    finite_residue_integral_closure (R := S) (F := F) (E := E)
  exact ⟨dvrB, fractionB, completeB, characteristic, finite_residue,
    injectiveA, injectiveB, T, Q, σT, σQ, integralT, integralQ,
    originalT, originalQ, inertiaT, inertiaQ,
    m, n, positiveT, positiveQ, orderT, orderQ⟩

#print axioms registered_complete_support_finite_data

end
end BealCM.FiveFibre.IntegralTower
