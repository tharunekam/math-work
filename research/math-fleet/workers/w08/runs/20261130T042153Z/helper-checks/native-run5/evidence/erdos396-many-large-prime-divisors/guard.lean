open scoped BigOperators

namespace Research.Erdos396.AlignedLargePrimeCount.Guards

theorem many_large_prime_divisors : ∀ (N L s : ℕ),
    19 ≤ L → L ≤ N →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1 →
    N.descFactorial L ∣ N.centralBinom →
    2 * L ≤ ((N.descFactorial L).primeFactors.filter (fun p => L < p)).card :=
  _root_.Research.Erdos396.AlignedLargePrimeCount.many_large_prime_divisors

end Research.Erdos396.AlignedLargePrimeCount.Guards
