namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.RealPointMass ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

theorem charZero_domain_of_local_component_mass
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
,
      ((∃ n : ℤ, Nonempty (A ≃+* Localization.Away (n : R))) ∨
      (∃ (n : ℤ) (P : minimalPrimes (Localization.Away (n : S)))
        (a : (Localization.Away (n : S)) ⧸ P.1), Nonempty (A ≃+* Localization.Away a))) →
      ∀ (d : ℕ), ringKrullDim A = (d + 1 : ℕ) →
        (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = (d + 1 : ℕ)) →
        ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    IsDomain S := by
  obtain ⟨z, hz, d, _, hdim, hlocal, _, _⟩ := exists_arithmetic_open_data e
  let T := Localization.Away (z : R)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hzR
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  letI : CharZero T := (RingHom.charZero_iff (ϕ := algebraMap R T) (IsLocalization.injective T hpow)).mp inferInstance
  letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
  obtain ⟨w, hw, hmass⟩ := massOpen T (Or.inl ⟨z, ⟨RingEquiv.refl T⟩⟩) d hdim (fun m => (hlocal m).trans hdim)
  let n := z * w
  let V := Localization.Away (n : R)
  let A := Localization.Away (n : S)
  have hnR : (n : R) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hz hw)
  letI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors V
    (powers_le_nonZeroDivisors_of_noZeroDivisors hnR)
  letI ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) := canonical_int_finiteType A _ ftA
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsReduced S := Reducedness.reduced_of_exact_completion_equiv e
  have hmassV : Tendsto (normalizedMass V (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [normalizedMass_congr (Spreading.iteratedIntegerOpenEquiv R z w) (d + 1)]
    exact hmass
  rw [normalizedMass_integer_open_eq e n (d + 1)] at hmassV
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e n
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal V) bot_ne_top
  letI : Nontrivial A := (σ ⟨M, hM⟩).toPrimeSpectrum.nontrivial
  have uniform (s : MaximalSpectrum A) : ringKrullDim (Stalk s) = (d + 1 : ℕ) := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans (uniform_stalk_on_smaller_open R z w _ (fun m => (hlocal m).trans hdim) r)
  have privateMass (Q : minimalPrimes A) (f : A) (hf : f ∉ Q.1)
      (hpriv : ∀ P : minimalPrimes A, P ≠ Q → f ∈ P.1) :
      ∃ w : ℤ, Tendsto (normalizedMass
        (Localization.Away (w : Localization.Away (Ideal.Quotient.mk Q.1 f))) (d+1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    let B := A ⧸ Q.1
    let b := Ideal.Quotient.mk Q.1 f
    let C := Localization.Away b
    letI : Q.1.IsPrime := Q.property.1.1
    letI : CharZero B := target_integer_open_component_charZero e n Q
    letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
    letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
    have hb : b ≠ 0 := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hbp := powers_le_nonZeroDivisors_of_noZeroDivisors hb
    letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hbp
    letI : CharZero C := (RingHom.charZero_iff (ϕ := algebraMap B C) (IsLocalization.injective C hbp)).mp inferInstance
    letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
    have hu := private_open_uniform_dimension A _ uniform Q f hpriv
    obtain ⟨k, _, hk⟩ := massOpen C (Or.inr ⟨n, Q, b, ⟨RingEquiv.refl C⟩⟩) d (dimension_of_uniform_stalks C _ hu) hu
    exact ⟨k, hk⟩
  apply domain_of_target_integer_open e n hnR
  apply domain_of_component_subopen_masses A (d + 1) hmassV
  · intro Q
    obtain ⟨x, hx, hp⟩ := exists_private_function A Q
    obtain ⟨k, hk⟩ := privateMass Q x hx hp
    let x' := Ideal.Quotient.mk Q.1 x
    refine ⟨x' * (k : A ⧸ Q.1), ?_⟩
    rw [normalizedMass_congr (principalIntegerOpenEquiv (A ⧸ Q.1) x' k) _]
    exact hk
  · intro Q a ha
    obtain ⟨x, hx, hp⟩ := exists_private_function A Q
    have hax : a * x ∉ Q.1 := fun hm => (Q.property.1.1.mem_or_mem hm).elim ha hx
    obtain ⟨k, hk⟩ := privateMass Q (a*x) hax (fun P hP => P.1.mul_mem_left a (hp P hP))
    let B := A ⧸ Q.1
    let a' := Ideal.Quotient.mk Q.1 a
    let x' := Ideal.Quotient.mk Q.1 x
    let C := Localization.Away a'
    have e₁ := twoPrincipalOpenEquiv B a' (x' * (k : B))
    rw [← mul_assoc] at e₁
    let e₂ := principalIntegerOpenEquiv B (a' * x') k
    refine ⟨algebraMap B C (x' * (k : B)), ?_⟩
    rw [normalizedMass_congr (e₁.symm.trans e₂) _]
    have hval : Ideal.Quotient.mk Q.1 (a * x) = a' * x' := map_mul _ _ _
    exact (congrArg (fun b : B => Tendsto
      (normalizedMass (Localization.Away (k : Localization.Away b)) (d + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1)) hval).mp hk


end ProfiniteDomain.TwoComponentMass
