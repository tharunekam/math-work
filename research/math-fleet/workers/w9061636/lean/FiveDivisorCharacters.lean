import FiveFractionalDivisorOrder
import Mathlib.RingTheory.ClassGroup.Basic

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {G : Type*} [CommGroup G]

private theorem finite_character_support (values : HeightOneSpectrum R → G)
    (I : FractionalIdeal R⁰ (FractionRing R)) :
    Function.HasFiniteMulSupport
      (fun q : HeightOneSpectrum R => values q ^ FractionalIdeal.count (FractionRing R) q I) := by
  have finite : Function.HasFiniteSupport
      (fun q : HeightOneSpectrum R => FractionalIdeal.count (FractionRing R) q I) := by
    simpa [Function.HasFiniteSupport, Function.support, Filter.eventually_cofinite] using
      FractionalIdeal.finite_factors (K := FractionRing R) I
  apply finite.subset
  intro q member
  change FractionalIdeal.count (FractionRing R) q I ≠ 0
  intro zero
  change values q ^ FractionalIdeal.count (FractionRing R) q I ≠ 1 at member
  exact member (by rw [zero, zpow_zero])

/-- An arbitrary assignment to the actual height-one primes extends
multiplicatively to the genuine group of fractional divisors. -/
def divisorCharacter (values : HeightOneSpectrum R → G) :
    (FractionalIdeal R⁰ (FractionRing R))ˣ →* G where
  toFun I := ∏ᶠ q : HeightOneSpectrum R,
    values q ^ FractionalIdeal.count (FractionRing R) q I
  map_one' := by
    simp only [Units.val_one, FractionalIdeal.count_one, zpow_zero, finprod_one]
  map_mul' I J := by
    change (∏ᶠ q : HeightOneSpectrum R, values q ^
      FractionalIdeal.count (FractionRing R) q
        ((I : FractionalIdeal R⁰ (FractionRing R)) * J)) = _
    simp only [FractionalIdeal.count_mul _ _ I.ne_zero J.ne_zero, zpow_add]
    exact finprod_mul_distrib (finite_character_support values I)
      (finite_character_support values J)

def nonzeroPrimeIdeal (q : HeightOneSpectrum R) : (Ideal R)⁰ :=
  ⟨q.asIdeal, mem_nonZeroDivisors_of_ne_zero q.ne_bot⟩

def integralDivisorCharacter (values : HeightOneSpectrum R → G) : (Ideal R)⁰ →* G :=
  (divisorCharacter values).comp (FractionalIdeal.mk0 (FractionRing R))

theorem divisor_character_prime (values : HeightOneSpectrum R → G)
    (q : HeightOneSpectrum R) :
    integralDivisorCharacter values (nonzeroPrimeIdeal q) = values q := by
  change (∏ᶠ v : HeightOneSpectrum R, values v ^
    FractionalIdeal.count (FractionRing R) v
      (q.asIdeal : FractionalIdeal R⁰ (FractionRing R))) = values q
  rw [finprod_eq_single _ q (fun v different => by
    rw [FractionalIdeal.count_maximal_coprime _ _ different.symm, zpow_zero]),
    FractionalIdeal.count_self, zpow_one]

/-- Every nonzero integral ideal has one finite family of its actual
height-one prime factors, including every multiplicity. -/
theorem finite_prime_factorization (I : (Ideal R)⁰) :
    ∃ n : ℕ, ∃ q : Fin n → HeightOneSpectrum R,
      (∏ i, nonzeroPrimeIdeal (q i)) = I := by
  classical
  have finite_factors (l : Multiset (Ideal R))
      (prime : ∀ P ∈ l, P ≠ ⊥ ∧ P.IsPrime) :
      ∃ n : ℕ, ∃ q : Fin n → HeightOneSpectrum R,
        (∏ i, (q i).asIdeal) = l.prod := by
    induction l using Multiset.induction_on with
    | empty => exact ⟨0, Fin.elim0, by simp⟩
    | cons P l ih =>
        obtain ⟨nonzeroP, primeP⟩ := prime P (by simp)
        obtain ⟨n, q, factors⟩ := ih (fun Q member => prime Q (by simp [member]))
        refine ⟨n + 1, Fin.cons ⟨P, primeP, nonzeroP⟩ q, ?_⟩
        simpa [Fin.prod_univ_succ, factors]
  have nonzeroI : (I : Ideal R) ≠ ⊥ := nonZeroDivisors.ne_zero I.property
  obtain ⟨n, q, factors⟩ := finite_factors
    (UniqueFactorizationMonoid.normalizedFactors (I : Ideal R)) (by
      intro P member
      obtain ⟨prime, contains⟩ := (Ideal.mem_normalizedFactors_iff nonzeroI).mp member
      exact ⟨fun zero => nonzeroI (le_bot_iff.mp (zero ▸ contains)), prime⟩)
  refine ⟨n, q, ?_⟩
  apply Subtype.ext
  simpa [nonzeroPrimeIdeal,
    Ideal.prod_normalizedFactors_eq_self nonzeroI] using factors

#print axioms divisorCharacter
#print axioms divisor_character_prime
#print axioms finite_prime_factorization

end
end BealCM.FiveFibre.ProjectiveCorrespondence
