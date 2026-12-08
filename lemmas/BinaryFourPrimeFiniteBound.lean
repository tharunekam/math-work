import BinaryResidualFiniteBound

namespace BinaryFourPrimeFiniteBound

/-- If every repeated odd prime is 23, 41, 53 or 97, and three divides the
odd half-exponent at two, each of its prime divisors congruent to one modulo
eight exceeds 4096. Several of the four primes may be repeated. -/
theorem prime_gt_4096 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → BinaryLeastPrime53.IsExceptional q)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have hn13 := BinaryResidualFiniteBound.thirteen_dvd_of_three h hb om three
  by_contra! le
  rcases BinaryLeastPrime53.finite_alternatives_four h uniq hn13 binary om hp hd le res with rfl | rfl
  · exact BinaryResidualTripleExclusions.excludes_7971_of_support
      (S := BinaryLeastPrime53.IsExceptional) h uniq hb om (by decide)
      ((by decide : Nat.Coprime 3 2657).mul_dvd_of_dvd_of_dvd three hd)
  · exact BinaryResidualTripleExclusions.excludes_11283_of_support
      (S := BinaryLeastPrime53.IsExceptional) h uniq hb om (by decide)
      ((by decide : Nat.Coprime 3 3761).mul_dvd_of_dvd_of_dvd three hd)

end BinaryFourPrimeFiniteBound
