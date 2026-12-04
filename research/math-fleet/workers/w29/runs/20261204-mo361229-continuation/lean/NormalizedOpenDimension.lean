module

public import LocalizedClosedPoints
public import LocalComponentDimension
public import CompletionLocalDimension
public import RegularIntegers

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

set_option maxHeartbeats 1200000 in
/-- Local dimensions match at all closed points of the two actual principal opens. -/
theorem exists_localized_matching_dimensions (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : MaximalSpectrum (Localization.Away (z : R)) ≃ MaximalSpectrum (Localization.Away (z : S)),
      ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  refine ⟨τ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ (a r)).1
  have hpoint : b (τ r) = σ (a r) := b.apply_symm_apply _
  calc
    ringKrullDim (Stalk r) = ringKrullDim (Stalk (a r).1) := localizedClosedDimension _ _ _
    _ = ringKrullDim (Stalk (σ (a r)).1) := Components.localDimension_eq_of_completionEquiv (Stalk (a r).1) (Stalk (σ (a r)).1) g
    _ = ringKrullDim (Stalk (b (τ r)).1) := congrArg (fun s : {v : MaximalSpectrum S // (z : S) ∉ v.1} => ringKrullDim (Stalk s.1)) hpoint.symm
    _ = ringKrullDim (Stalk (τ r)) := (localizedClosedDimension _ _ _).symm

private theorem pointDimension_le_global {T : Type*} [CommRing T] (q : PrimeSpectrum T) :
    ringKrullDim (Localization.AtPrime q.asIdeal) ≤ ringKrullDim T :=
  (IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal)).le.trans
    (Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top)

/-- On a normalized source open it suffices to know the source's uniform
closed dimensions. No dimension assertion about points over the excluded primes is used. -/
theorem localized_componentDimension_eq (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (hd : ∀ r : MaximalSpectrum (Localization.Away (z : R)),
      ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R)))
    (P : minimalPrimes (Localization.Away (z : S))) :
    ringKrullDim (Localization.Away (z : S) ⧸ P.1) = ringKrullDim (Localization.Away (z : R)) := by
  let A := Localization.Away (z : R)
  let B := Localization.Away (z : S)
  let : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := ℤ) (B := B)
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e z
  have hu (s : MaximalSpectrum B) : ringKrullDim (Stalk s) = ringKrullDim A := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans (hd r)
  have hglobal : ringKrullDim B ≤ ringKrullDim A := by
    apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro m hm
    let s : MaximalSpectrum B := ⟨m, hm⟩
    let : m.IsPrime := hm.isPrime
    exact ((IsLocalization.AtPrime.ringKrullDim_eq_height m (Stalk s)).symm.trans (hu s)).le
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans hglobal) ?_
  have h1 : (1 : B) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  let q := Components.quotientPoint P.1 s.toPrimeSpectrum hPs
  calc
    ringKrullDim A = ringKrullDim (Stalk s) := (hu s).symm
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ ≤ ringKrullDim (B ⧸ P.1) := pointDimension_le_global q

/-- The target injects into its principal localization whenever the chosen
integer is nonzero in the source domain. -/
theorem target_injective_to_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (algebraMap S (Localization.Away (z : S))) := by
  intro x y h
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (z : S))
    (Localization.Away (z : S))).mp h
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff t.1 (z : S)).mp t.2
  have hz' : ((z ^ k : ℤ) : R) ≠ 0 := by simpa only [Int.cast_pow] using pow_ne_zero k hz
  apply Reducedness.int_mul_injective_of_equiv e (z ^ k) hz'
  simpa only [Int.cast_pow, ← hk] using ht

/-- Domainhood of the normalized target open descends to the original ring. -/
theorem domain_of_target_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) (hd : IsDomain (Localization.Away (z : S))) : IsDomain S := by
  let : IsDomain (Localization.Away (z : S)) := hd
  let f := algebraMap S (Localization.Away (z : S))
  have hi : Function.Injective f := target_injective_to_integer_open e z hz
  have hp : (⊥ : Ideal S).IsPrime := by
    rw [← Ideal.comap_bot_of_injective f hi]
    infer_instance
  exact (RingEquiv.quotientBot S).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

end ProfiniteDomain.Decomposition
