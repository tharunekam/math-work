import FiveRegisteredSupportPair
import FiveRegisteredResidueMap

namespace BealCM.FiveFibre.IntegralTower
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem finite_alg_equiv_ring_order {K E : Type*} [CommSemiring K] [Semiring E]
    [Algebra K E] (σ : E ≃ₐ[K] E) (n : ℕ) (order : σ ^ n = 1) :
    σ.toRingEquiv ^ n = 1 := by
  have mapped := congrArg (MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) E) order
  simpa only [map_pow, map_one, MulSemiringAction.toRingEquiv_algEquiv] using mapped

/-- The paired actual complete support model supplies every coefficient
input for registered common-open reduction. The field embeddings,
residue characteristic, residue-trivial actions and finite ring orders
are all derived on the same integral closure. -/
theorem registered_complete_support_reduction_data (y : ℤ)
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
          CharP (IsLocalRing.ResidueField B) 5 ∧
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
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  letI : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  let f := algebraMap A F
  let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  obtain ⟨dvrS, fractionS, _, _, ⟨residueS⟩⟩ :=
    registered_complete_maximal_order y hc
  haveI : IsDiscreteValuationRing S := dvrS
  haveI : IsFractionRing S F := fractionS
  have injectiveAS : Function.Injective (algebraMap A S) := by
    intro x z equality
    apply IsFractionRing.injective A F
    exact congrArg (fun s : S => (s : F)) equality
  obtain ⟨groundAlgebra, tower, finite, lifts⟩ := registered_support_pair y hc i hi
  letI : Algebra ℚ_[5] F := groundAlgebra
  refine ⟨groundAlgebra, tower, finite, ?_⟩
  intro E field algebraFE algebraKE scalarTower finiteE galoisE
  letI : Algebra S E := ((algebraMap F E).comp (algebraMap S F)).toAlgebra
  haveI : IsScalarTower S F E := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure S E
  obtain ⟨dvrB, fractionB, completeB, T, Q, σT, σQ, integralT, integralQ,
    originalT, originalQ, inertiaT, inertiaQ, m, n, positiveT, positiveQ, orderT, orderQ⟩ :=
    lifts E
  haveI : IsDiscreteValuationRing B := dvrB
  haveI : IsFractionRing B E := fractionB
  have injectiveSB : Function.Injective (algebraMap S B) := by
    intro x z equality
    apply IsFractionRing.injective S F
    apply (algebraMap F E).injective
    simpa only [← IsScalarTower.algebraMap_apply S F E,
      IsScalarTower.algebraMap_apply S B E] using
      congrArg (algebraMap B E) equality
  haveI : FaithfulSMul S B :=
    (faithfulSMul_iff_algebraMap_injective S B).mpr injectiveSB
  haveI : IsLocalHom (algebraMap S B) := inferInstance
  have characteristic : CharP (IsLocalRing.ResidueField B) 5 :=
    extension_residue_characteristic (algebraMap S B) residueS
  exact ⟨dvrB, fractionB, completeB, characteristic,
    injectiveSB.comp injectiveAS, IsFractionRing.injective B E,
    T, Q, σT, σQ, integralT, integralQ, originalT, originalQ, inertiaT, inertiaQ,
    m, n, positiveT, positiveQ, finite_alg_equiv_ring_order T m orderT,
    finite_alg_equiv_ring_order Q n orderQ⟩

#print axioms finite_alg_equiv_ring_order
#print axioms registered_complete_support_reduction_data

end
end BealCM.FiveFibre.IntegralTower
