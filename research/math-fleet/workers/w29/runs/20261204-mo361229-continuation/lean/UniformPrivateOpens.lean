module

public import PositiveRelativeMass

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.RealPointMass ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- A single function separates one minimal component from all the others. -/
theorem exists_private_function (A : Type) [CommRing A] [IsNoetherianRing A]
    (Q : minimalPrimes A) :
    ∃ x : A, x ∉ Q.1 ∧ ∀ P : minimalPrimes A, P ≠ Q → x ∈ P.1 := by
  classical
  letI := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  letI : Q.1.IsPrime := Q.property.1.1
  have choose_factor (P : minimalPrimes A) : ∃ x : A, x ∉ Q.1 ∧ (P ≠ Q → x ∈ P.1) := by
    by_cases heq : P = Q
    · exact ⟨1, fun h => Q.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun h => (h heq).elim⟩
    · have hn : ¬ P.1 ≤ Q.1 := fun hle => heq (Subtype.ext
        (le_antisymm hle (Q.property.2 ⟨P.property.1.1, bot_le⟩ hle)))
      obtain ⟨x, hxP, hxQ⟩ : ∃ x : A, x ∈ P.1 ∧ x ∉ Q.1 := by
        by_contra! h
        exact hn fun a ha => h a ha
      exact ⟨x, hxQ, fun _ => hxP⟩
  choose f hQ hP using choose_factor
  refine ⟨∏ P, f P, fun h => ?_, fun P hne => ?_⟩
  · obtain ⟨i, _, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hQ i hmem
  · exact P.1.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ P)) (hP P hne)

/-- At every closed point of the private open the local prime interval in
the minimal quotient agrees with the ambient interval. -/
theorem private_open_uniform_dimension (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (D : WithBot ℕ∞) (hD : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = D)
    (Q : minimalPrimes A) (f : A) (hpriv : ∀ P : minimalPrimes A, P ≠ Q → f ∈ P.1)
    (r : MaximalSpectrum (Localization.Away (Ideal.Quotient.mk Q.1 f))) :
    ringKrullDim (Stalk r) = D := by
  let B := A ⧸ Q.1
  let b := Ideal.Quotient.mk Q.1 f
  letI : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
  let u := closedPointsLocalizedEquiv B b
  let q := quotientClosedPointsEquiv A Q.1
  let t := (u r).1
  let s := (q t).1
  have hs : Q.1 ≤ s.asIdeal := (q t).2
  have hfs : f ∉ s.asIdeal := (u r).2
  have only (P : minimalPrimes A) (hP : P.1 ≤ s.asIdeal) : P = Q := by
    by_contra hn
    exact hfs (hP (hpriv P hn))
  have he := localDimension_eq_quotient Q.1 s.toPrimeSpectrum (fun J hJ =>
    le_every_prime_below_private_closedPoint Q s only J.asIdeal J.isPrime hJ)
  let t' := q.symm ⟨s, hs⟩
  have ht : t' = t := q.symm_apply_apply t
  calc
    _ = ringKrullDim (Stalk t) := localizedClosedDimension B b r
    _ = ringKrullDim (Stalk t') := congrArg (fun m : MaximalSpectrum B => ringKrullDim (Stalk m)) ht.symm
    _ = ringKrullDim (Stalk s) := he.symm
    _ = D := hD s

theorem dimension_of_uniform_stalks (A : Type) [CommRing A] [Nontrivial A]
    (D : WithBot ℕ∞) (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = D) :
    ringKrullDim A = D := by
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro I hI
    letI : I.IsPrime := hI.isPrime
    let m : MaximalSpectrum A := ⟨I,hI⟩
    exact ((IsLocalization.AtPrime.ringKrullDim_eq_height I (Stalk m)).symm.trans (h m)).le
  · obtain ⟨I, hI, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
    let m : MaximalSpectrum A := ⟨I,hI⟩
    exact (h m).symm.le.trans ((IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal (Stalk m)).le.trans
      (Ideal.height_le_ringKrullDim_of_ne_top m.isMaximal.ne_top))

/-- Combining a principal open with another principal open of the base ring
amounts to inverting the product. -/
noncomputable def twoPrincipalOpenEquiv (A : Type) [CommRing A] (x y : A) :
    Localization.Away (x * y) ≃+* Localization.Away (algebraMap A (Localization.Away x) y) := by
  let B := Localization.Away x
  let C := Localization.Away (algebraMap A B y)
  letI : IsLocalization.Away (x * y) C := IsLocalization.Away.mul' B C x y
  exact (IsLocalization.algEquiv (Submonoid.powers (x*y)) _ C).toRingEquiv

noncomputable def principalIntegerOpenEquiv (A : Type) [CommRing A] (x : A) (w : ℤ) :
    Localization.Away (x * (w : A)) ≃+* Localization.Away (w : Localization.Away x) := by
  let B := Localization.Away x
  let C := Localization.Away (w : B)
  letI : IsLocalization.Away (algebraMap A B (w : A)) C := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away (x * (w : A)) C := IsLocalization.Away.mul' B C x (w : A)
  exact (IsLocalization.algEquiv (Submonoid.powers (x * (w : A))) _ C).toRingEquiv

/-- It suffices to have one order-one integer open for domains with uniform
closed stalk dimension. A private open of each selected component has this
property, simultaneously with any additional disjointness condition. -/
theorem charZero_domain_transfer_of_uniform_domain_integer_open_mass
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (d : ℕ), ringKrullDim A = (d + 1 : ℕ) →
        (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = (d + 1 : ℕ)) →
        ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) :
    IsDomain S := by
  obtain ⟨z, hz, d, _, hdim, hlocal, _, _⟩ := exists_arithmetic_open_data e
  let T := Localization.Away (z : R)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hzR
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  letI : CharZero T := (RingHom.charZero_iff (ϕ := algebraMap R T) (IsLocalization.injective T hpow)).mp inferInstance
  letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
  obtain ⟨w, hw, hmass⟩ := massOpen T d hdim (fun m => (hlocal m).trans hdim)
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
    obtain ⟨k, _, hk⟩ := massOpen C d (dimension_of_uniform_stalks C _ hu) hu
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

/-- Relative dimension zero uses the Dedekind pole. Only domains of
positive relative dimension with uniform closed stalks need analytic input. -/
theorem charZero_domain_transfer_of_positive_uniform_mass
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (k : ℕ), ringKrullDim A = ((k + 1) + 1 : ℕ) →
        (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((k + 1) + 1 : ℕ)) →
        ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) ((k+1)+1))
          (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) :
    IsDomain S := by
  apply charZero_domain_transfer_of_uniform_domain_integer_open_mass _ e
  intro A _ _ _ _ d hd hu
  cases d with
  | zero => exact mass_one_integer_open_of_dimension_one A (by simpa using hd)
  | succ k => exact massOpen A k hd hu

end ProfiniteDomain.TwoComponentMass
