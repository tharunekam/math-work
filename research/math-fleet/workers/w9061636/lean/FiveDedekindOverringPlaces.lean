import FiveDiscreteValuationUniqueness
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

section PrincipalOrder
variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

theorem adic_valuation_algebraMap_principal_count
    (p : HeightOneSpectrum R) (a : R) (nonzero : a ≠ 0) :
    p.valuation L (algebraMap R L a) =
      WithZero.exp (-(FractionalIdeal.count L p
        (FractionalIdeal.spanSingleton R⁰ (algebraMap R L a)))) := by
  have principal_nonzero : (Ideal.span {a} : Ideal R) ≠ 0 := by
    simpa only [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using nonzero
  rw [p.valuation_of_algebraMap, p.intValuation_if_neg nonzero,
    ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe L p principal_nonzero]

/-- The stock adic valuation and the actual fractional-ideal exponent
use exactly opposite integer signs on every nonzero field element. -/
theorem adic_valuation_principal_count
    (p : HeightOneSpectrum R) (x : L) (nonzero : x ≠ 0) :
    p.valuation L x =
      WithZero.exp (-(FractionalIdeal.count L p
        (FractionalIdeal.spanSingleton R⁰ x))) := by
  obtain ⟨a, b, denominator, rfl⟩ := IsFractionRing.div_surjective R x
  have nonzero_a : a ≠ 0 := by
    intro zero
    simp [zero] at nonzero
  have nonzero_b : b ≠ 0 := nonZeroDivisors.ne_zero denominator
  have image_a : algebraMap R L a ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := R) (K := L)).not.mpr nonzero_a
  have image_b : algebraMap R L b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := R) (K := L)).not.mpr nonzero_b
  have factorization :
      FractionalIdeal.spanSingleton R⁰ (algebraMap R L a / algebraMap R L b) =
        FractionalIdeal.spanSingleton R⁰ (algebraMap R L a) *
          (FractionalIdeal.spanSingleton R⁰ (algebraMap R L b))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.spanSingleton_mul_spanSingleton, div_eq_mul_inv]
  rw [factorization,
    FractionalIdeal.count_mul L p
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_a)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_b)),
    FractionalIdeal.count_inv,
    map_div₀, adic_valuation_algebraMap_principal_count p a nonzero_a,
    adic_valuation_algebraMap_principal_count p b nonzero_b,
    ← WithZero.exp_sub]
  congr 1
  ring

end PrincipalOrder

section Overring
variable {R S L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Field L]
    [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] [IsFractionRing R L] [IsFractionRing S L]

/-- A Dedekind overring inside the same fraction field has the same
local valuation ring at each surviving nonzero prime. -/
theorem overring_valuation_subring_eq
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal) :
    HeightOneSpectrum.valuationSubringAtPrime L p =
      HeightOneSpectrum.valuationSubringAtPrime L q := by
  apply ValuationSubring.eq_of_le_of_ne_top
  · rintro x ⟨a, b, outside, rfl⟩
    have outside_image : algebraMap R S b ∉ q.asIdeal := by
      change b ∉ q.asIdeal.under R
      rw [contraction]
      exact outside
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    change q.valuation L (algebraMap R L a * (algebraMap R L b)⁻¹) ≤ 1
    rw [← IsScalarTower.algebraMap_apply R S L a,
      ← IsScalarTower.algebraMap_apply R S L b,
      map_mul, map_inv₀, q.valuation_eq_one_iff_notMem.mpr outside_image,
      inv_one, mul_one]
    exact q.valuation_le_one (algebraMap R S a)
  · rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    simpa only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not] using
      (inferInstance : (q.valuation L).IsNontrivial)

/-- Birational overring inclusions preserve the normalized valuation,
including its integer scale. -/
theorem overring_valuation_eq
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal) :
    p.valuation L = q.valuation L := by
  apply surjective_discrete_valuations_eq _ _
    (p.valuation_surjective L) (q.valuation_surjective L)
  apply Valuation.isEquiv_iff_valuationSubring.mpr
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact overring_valuation_subring_eq p q contraction

/-- Principal fractional-ideal orders are unchanged when the same
prime is computed in a Dedekind overring of the common function field. -/
theorem overring_principal_count
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal)
    (x : L) (nonzero : x ≠ 0) :
    FractionalIdeal.count L p (FractionalIdeal.spanSingleton R⁰ x) =
      FractionalIdeal.count L q (FractionalIdeal.spanSingleton S⁰ x) := by
  have values := congrArg (fun v : Valuation L ℤᵐ⁰ => v x)
    (overring_valuation_eq p q contraction)
  rw [adic_valuation_principal_count p x nonzero,
    adic_valuation_principal_count q x nonzero] at values
  exact neg_inj.mp (WithZero.exp_injective values)

/-- Two surviving nonzero primes of a birational Dedekind overring
with the same contraction are equal. -/
theorem overring_height_one_eq
    (p : HeightOneSpectrum R) (q₀ q₁ : HeightOneSpectrum S)
    (contraction₀ : q₀.asIdeal.under R = p.asIdeal)
    (contraction₁ : q₁.asIdeal.under R = p.asIdeal) : q₀ = q₁ := by
  apply HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := L)
  apply Valuation.IsEquiv.of_eq
  exact (overring_valuation_eq p q₀ contraction₀).symm.trans
    (overring_valuation_eq p q₁ contraction₁)

end Overring

#print axioms adic_valuation_algebraMap_principal_count
#print axioms adic_valuation_principal_count
#print axioms overring_valuation_subring_eq
#print axioms overring_valuation_eq
#print axioms overring_principal_count
#print axioms overring_height_one_eq

end
end BealCM.FiveFibre.ProjectiveCorrespondence
