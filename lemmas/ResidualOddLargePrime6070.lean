import ResidualOddGap6070
import ResidualOdd169Sq6070
import ResidualOdd361Sq6070
import ResidualLargePrime6070

/-! An admissible odd exponent in R4.H1 has a prime divisor above 127; all
odd exponents supported on primes at most 127 are therefore excluded. -/

namespace ResidualOddGap6070

/-- A large prime factor is necessary, with no bound on the exponent or the support. -/
theorem registered_odd_has_large_prime {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) : ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  have large := registered_odd_gt_127 T S hq q2 hk ha tp outer eligible admissible
  have avoid := eligible.2.2.1
  obtain ⟨_,_,points,supply,_,balance⟩ := admissible
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (points p hp).1
  have e13 := ResidualOddChains6070.index_169_excluded S ha hq avoid pr supply balance
  have e19 := ResidualOddChains6070.index_361_excluded S ha hq avoid pr supply balance
  exact ResidualOddChains6070.residual_large_prime S ha large hq avoid pr supply balance e13 e19

end ResidualOddGap6070
