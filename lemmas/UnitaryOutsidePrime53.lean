import OMAReductions.R_Erdos1052_erdos_1052_R1
import OutsidePrimePrimary
import OutsidePrimeCount
import OutsideSectorSelection

/-! Distinct odd prime divisors of a unitary perfect number whose unique
repeated odd prime is 53. -/
namespace UnitaryOutsidePrime53

/-- When the binary exponent is 2 modulo 4 and the exponent of 53 is
2^k times an odd integer t, every positive divisor of t accounts for two
distinct odd primes in addition to the four exceptional primes. -/
theorem outside_prime_bounds {n k t : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n % 4 = 2) (hk : 2 ≤ k)
    (level : n.factorization 53 = 2^k*t) (oddT : Odd t) :
    2*t.divisors.card+4 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n := by
  have hn := unit.2.ne'
  have balance : OutsidePrimeBalance.Balance n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have binary' : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have facts := OutsidePrimePrimary.facts hn balance unique binary' hk level
  obtain ⟨x,square⟩ := facts.square_plus_one
  obtain ⟨Q,injective,carriers⟩ := OutsideSectorSelection.choose_carriers_complete
    (Nat.two_pow_pos k) oddT (Nat.odd_iff.mpr facts.odd_mod) facts.squarefree
  obtain ⟨lower,upper⟩ := OutsidePrimeCount.of_carriers hn balance unique binary' facts.odd_mod
    facts.dvd_n facts.dvd_component square Q injective carriers
  exact ⟨lower, (Nat.factorization_def n Nat.prime_two) ▸ upper⟩

/-- In particular the binary exponent itself exceeds twice the divisor count
by at least four. -/
theorem binary_exponent_lower {n k t : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n % 4 = 2) (hk : 2 ≤ k)
    (level : n.factorization 53 = 2^k*t) (oddT : Odd t) :
    2*t.divisors.card+4 ≤ padicValNat 2 n := by
  obtain ⟨lower, upper⟩ := outside_prime_bounds unit unique binary hk level oddT
  exact lower.trans upper

#print axioms outside_prime_bounds
#print axioms binary_exponent_lower
end UnitaryOutsidePrime53
