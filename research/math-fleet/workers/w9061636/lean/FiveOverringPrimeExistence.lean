import FiveDedekindOverringPlaces
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open IsDedekindDomain

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- Integrality carries regularity of the source-local coefficient
ring to every element of its actual normalization. -/
theorem normalization_regular_at_source_place
    {A R L : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra A L] [Algebra R L] [IsFractionRing R L]
    (p : HeightOneSpectrum R)
    (regular : ∀ a : A, algebraMap A L a ∈
      HeightOneSpectrum.valuationSubringAtPrime L p)
    (d : integralClosure A L) :
    (d : L) ∈ HeightOneSpectrum.valuationSubringAtPrime L p := by
  exact (Subring.integralClosure_le_iff
    (R := A) (T := (HeightOneSpectrum.valuationSubringAtPrime L p).toSubring)).mpr
      regular d.property

/-- If an actual overring is regular at a nonzero base prime, the
local residue homomorphism constructs a surviving prime above it. -/
theorem overring_prime_exists_of_regular
    {R S L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Field L]
    [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] [IsFractionRing R L]
    (p : HeightOneSpectrum R)
    (regular : ∀ s : S, algebraMap S L s ∈
      HeightOneSpectrum.valuationSubringAtPrime L p) :
    ∃ q : HeightOneSpectrum S, q.asIdeal.under R = p.asIdeal := by
  let O := HeightOneSpectrum.valuationSubringAtPrime L p
  let intoLocal : S →+* O :=
    { toFun := fun s => ⟨algebraMap S L s, regular s⟩
      map_one' := Subtype.ext (map_one (algebraMap S L))
      map_mul' x y := Subtype.ext (map_mul (algebraMap S L) x y)
      map_zero' := Subtype.ext (map_zero (algebraMap S L))
      map_add' x y := Subtype.ext (map_add (algebraMap S L) x y) }
  have square : intoLocal.comp (algebraMap R S) = algebraMap R O := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply R S L r).symm
  let M := (IsLocalRing.maximalIdeal O).comap intoLocal
  have prime : M.IsPrime := Ideal.IsPrime.comap intoLocal
  have contraction : M.under R = p.asIdeal := by
    change ((IsLocalRing.maximalIdeal O).comap intoLocal).comap (algebraMap R S) =
      p.asIdeal
    rw [Ideal.comap_comap, square]
    exact IsLocalization.AtPrime.under_maximalIdeal O p.asIdeal
  have injective : Function.Injective (algebraMap R S) := by
    intro a b equal
    apply IsFractionRing.injective R L
    simpa only [← IsScalarTower.algebraMap_apply R S L] using
      congrArg (algebraMap S L) equal
  have nonzero : M ≠ ⊥ := by
    intro zero
    have contradiction := contraction
    rw [zero] at contradiction
    change (⊥ : Ideal S).comap (algebraMap R S) = p.asIdeal at contradiction
    rw [Ideal.comap_bot_of_injective _ injective] at contradiction
    exact p.ne_bot contradiction.symm
  exact ⟨⟨M, prime, nonzero⟩, contraction⟩

/-- Every target-normalization place where the actual source-local
ring is regular survives in the actual source-local normalization. -/
theorem normalization_prime_exists_of_regular_source
    {A R L : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra A L] [Algebra R L] [IsFractionRing R L]
    [IsDedekindDomain (integralClosure A L)]
    [Algebra R (integralClosure A L)] [IsScalarTower R (integralClosure A L) L]
    (p : HeightOneSpectrum R)
    (regular : ∀ a : A, algebraMap A L a ∈
      HeightOneSpectrum.valuationSubringAtPrime L p) :
    ∃ q : HeightOneSpectrum (integralClosure A L), q.asIdeal.under R = p.asIdeal := by
  apply overring_prime_exists_of_regular p
  intro d
  exact normalization_regular_at_source_place p regular d

#print axioms normalization_regular_at_source_place
#print axioms overring_prime_exists_of_regular
#print axioms normalization_prime_exists_of_regular_source

end
end BealCM.FiveFibre.ProjectiveCorrespondence
