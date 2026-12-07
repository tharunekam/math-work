import LayerGcd
import ElementaryWitnesses

/-! # Two distinct prime divisors of a unitary-perfect candidate -/

namespace E1052Simultaneous

/-- The simultaneous exponent conditions make both hypotheses available from
the accepted unitary divisor identity. The two new prime divisors are distinct
from every prime dividing the established seeds. -/
theorem two_distinct_divisors {n : Nat}
    (hfirst : 13313 ^ 64 + 1 ∣ 2 * n) (hsecond : 39937 ^ 64 + 1 ∣ 2 * n) :
    ∃ q r : Nat, IsPrimeDivisor q ∧ IsPrimeDivisor r ∧ q ≠ r ∧
      q ∣ n ∧ r ∣ n ∧ ¬ q ∣ earlierSeeds ∧ ¬ r ∣ earlierSeeds := by
  rw [← first_odd_layer] at hfirst
  rw [← second_odd_layer] at hsecond
  have hA : firstCofactor ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hfirst
  have hB : secondCofactor ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hsecond
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd, hqold, hrold⟩ :=
    two_elementary_prime_divisors (by decide +kernel : 1 < firstCofactor)
      (by decide +kernel : 1 < secondCofactor) cofactor_coprime
      first_coprime_earlier second_coprime_earlier
  exact ⟨q, r, hq, hr, hqr, Nat.dvd_trans hqd hA, Nat.dvd_trans hrd hB, hqold, hrold⟩

#print axioms two_distinct_divisors

end E1052Simultaneous
