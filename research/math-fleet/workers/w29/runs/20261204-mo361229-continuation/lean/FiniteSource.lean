import FiniteCompletion
import FiniteResidueFields
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Spectrum.Maximal.Localization

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

/-- If all maximal residue fields of a Noetherian ring are finite, its finite quotients
separate elements. The map here is the diagonal into the registered inverse limit. -/
theorem toCompletion_injective_of_finite_residues (R : Type) [CommRing R] [IsNoetherianRing R]
    (residue : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) :
    Function.Injective (toCompletion R) := by
  intro x y hxy
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  let A := Localization.AtPrime m.1
  let M := IsLocalRing.maximalIdeal A
  change algebraMap R A x = algebraMap R A y
  apply AdicCompletion.of_injective M A
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [AdicCompletion.evalₐ_of]
  letI : Finite (R ⧸ m.1) := residue m
  let J : FinIdeal R := ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
  have hJ : Ideal.Quotient.mk (m.1 ^ n) x = Ideal.Quotient.mk (m.1 ^ n) y :=
    congrArg (projection R J) hxy
  simpa only [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] using
    congrArg (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 A n) hJ

/-- Finite-type integer algebras embed into their registered profinite completions. -/
theorem toCompletion_injective_of_finiteType (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Function.Injective (toCompletion R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact toCompletion_injective_of_finite_residues R (ProfiniteDomain.Arithmetic.finite_closed_residue R)

/-- Finiteness of the registered completion detects finiteness of a finite-type integer algebra. -/
theorem finite_of_finite_completion (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [Finite (profCompl R)] : Finite R :=
  Finite.of_injective (toCompletion R) (toCompletion_injective_of_finiteType R)

/-- Any finite ring is determined, among finite-type integer algebras, by its completion. -/
noncomputable def ringEquiv_of_finite_source (R S : Type) [CommRing R] [CommRing S]
    [Finite R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) : R ≃+* S := by
  letI : Finite (profCompl R) :=
    Finite.of_surjective (finiteCompletionEquiv R) (finiteCompletionEquiv R).surjective
  letI : Finite (profCompl S) := Finite.of_surjective e e.surjective
  letI : Finite S := finite_of_finite_completion S
  exact ((finiteCompletionEquiv R).trans e).trans (finiteCompletionEquiv S).symm

/-- The registered domain-transfer implication when only the source is assumed finite. -/
theorem finite_source_domain_transfer (R S : Type) [CommRing R] [CommRing S] [Finite R]
    (fg : Algebra.FiniteType ℤ S) (equiv : Nonempty (profCompl R ≃+* profCompl S))
    (domain : IsDomain R) : IsDomain S := by
  letI : Algebra.FiniteType ℤ S := fg
  letI : IsDomain R := domain
  obtain ⟨e⟩ := equiv
  exact (ringEquiv_of_finite_source R S e).symm.isDomain

end ProfiniteDomainResearch
