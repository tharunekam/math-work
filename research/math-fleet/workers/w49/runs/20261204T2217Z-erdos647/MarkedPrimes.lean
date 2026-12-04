import FormalConjectures.ErdosProblems.«647»

/-! The finite arithmetic implication used in the growing-window sieve for Erdős 647. -/

open scoped BigOperators
open ArithmeticFunction.sigma

namespace W49.MarkedPrimes

/-- Each nonzero prime exponent contributes a factor of at least two to the divisor count. -/
theorem two_pow_omega_le_sigma {m : ℕ} (hm : 0 < m) :
    2 ^ m.primeFactors.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm.ne']
  calc
    (2 : ℕ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have nonzero : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      omega

/-- The cardinal of any marked-prime set is at most the sum of the numbers of
prime factors of its possible predecessors. Overlap between shifts is allowed. -/
theorem card_le_sum_omega (n : ℕ) (K M : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (witness : ∀ p ∈ M, Nat.Prime p ∧ ∃ k ∈ K, p ∣ n-k) :
    M.card ≤ ∑ k ∈ K, (n-k).primeFactors.card := by
  have cover : M ⊆ K.biUnion (fun k => (n-k).primeFactors) := by
    intro p hp
    obtain ⟨prime, k, hk, divides⟩ := witness p hp
    refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
    have pos : 0 < n-k := Nat.sub_pos_of_lt (positive k hk)
    exact prime.mem_primeFactors divides pos.ne'
  exact (Finset.card_le_card cover).trans Finset.card_biUnion_le

/-- Every marked prime is supplied a predecessor. Its multiplicative contribution
to the total budget is then accounted for, even if several primes use one shift. -/
theorem pow_card_le_product (n : ℕ) (K M : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (witness : ∀ p ∈ M, Nat.Prime p ∧ ∃ k ∈ K, p ∣ n-k)
    (budget : ∀ k ∈ K, σ 0 (n-k) ≤ k+2) :
    (2 : ℕ) ^ M.card ≤ ∏ k ∈ K, (k+2) := by
  calc
    (2 : ℕ) ^ M.card ≤ 2 ^ (∑ k ∈ K, (n-k).primeFactors.card) :=
      Nat.pow_le_pow_right (by decide) (card_le_sum_omega n K M positive witness)
    _ = ∏ k ∈ K, (2 : ℕ) ^ (n-k).primeFactors.card :=
      (Finset.prod_pow_eq_pow_sum K (fun k => (n-k).primeFactors.card) 2).symm
    _ ≤ ∏ k ∈ K, (k+2) := Finset.prod_le_prod' (fun k hk =>
      (two_pow_omega_le_sigma (Nat.sub_pos_of_lt (positive k hk))).trans (budget k hk))

/-- Exactly those primes of the testing set whose residue class marks some shift. -/
noncomputable def markedPrimes (n : ℕ) (K P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => p.Prime ∧ ∃ k ∈ K, n ≡ k [MOD p])

/-- The residue-defined marked set used by the sieve obeys the product budget. -/
theorem marked_prime_budget (n : ℕ) (K P : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (budget : ∀ k ∈ K, σ 0 (n-k) ≤ k+2) :
    (2 : ℕ) ^ (markedPrimes n K P).card ≤ ∏ k ∈ K, (k+2) := by
  classical
  apply pow_card_le_product n K _ positive ?_ budget
  intro p hp
  have member : p ∈ P ∧ p.Prime ∧ ∃ k ∈ K, n ≡ k [MOD p] :=
    by simpa only [markedPrimes, Finset.mem_filter] using hp
  obtain ⟨_, prime, k, hk, same⟩ := member
  exact ⟨prime, k, hk, same.symm.dvd'⟩

#print axioms W49.MarkedPrimes.two_pow_omega_le_sigma
#print axioms W49.MarkedPrimes.card_le_sum_omega
#print axioms W49.MarkedPrimes.pow_card_le_product
#print axioms W49.MarkedPrimes.marked_prime_budget

end W49.MarkedPrimes
