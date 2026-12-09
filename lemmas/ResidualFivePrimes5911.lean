import Mathlib.Data.Nat.Prime.Basic
import ResidualFinsetSearch6070
import ResidualFiveSieve5911
import ResidualFivePrimeLists5911

/-! Every prime solution of the five-factor Euler balance enters the finite search. -/

namespace ResidualEffectiveBound

/-- The original stripped Euler balance with a bound of five on the number of odd primes. -/
def fivePrimeResidual5911 (N k₀ a : ℕ) (S : Finset ℕ) : Prop :=
  k₀ ≤ a + 1 ∧ S.card ≤ 5 ∧ (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧
    (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p

private theorem sieve_of_odd_prime {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    3 ≤ p ∧ fiveOddCandidate5911 p = true := by
  have sieve (d : ℕ) (hd : 1 < d) : p = d ∨ p % d ≠ 0 := by
    by_cases h : p % d = 0
    · have eqn := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
      exact Or.inl (by omega)
    · exact Or.inr h
  have two := hp.two_le
  refine ⟨by omega, ?_⟩
  simpa [fiveOddCandidate5911, hp.mod_two_eq_one_iff_ne_two.mpr odd] using
    (show (p = 3 ∨ p % 3 ≠ 0) ∧ (p = 5 ∨ p % 5 ≠ 0) from
      ⟨sieve 3 (by decide), sieve 5 (by decide)⟩)

/-- The successor of an odd prime is coprime to it and to every larger odd prime. -/
theorem successors_coprime_of_sorted_odd_primes (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (ordered : ps.Pairwise (· < ·)) : SuccessorCoprime5911 ps := by
  refine successor_coprime_of_odd_prime_list ps (fun p mem => ?_) ordered
  obtain ⟨hp, odd⟩ := primes p mem
  have two := hp.two_le
  exact ⟨by omega, hp.mod_two_eq_one_iff_ne_two.mpr odd, hp.eq_one_or_self_of_dvd⟩

/-- All exponents and sorted supports satisfying the original finite-set equation
occur in the computed list, with no assumed bound on the exponent. -/
theorem five_prime_residual_mem {N k₀ a : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k₀) (h : fivePrimeResidual5911 N k₀ a S) :
    (a, S.sort) ∈ fiveRange5911 N k₀ := by
  obtain ⟨ha, size, primes, eqn⟩ := h
  have original := (sort_mem_dyadicFactorSearch_iff fiveOddCandidate5911 5 N k₀ 3 a S hk).mpr
    ⟨ha, size, fun p hp => sieve_of_odd_prime (primes p hp).1 (primes p hp).2, eqn⟩
  obtain ⟨_, length, allowed, ordered, balance⟩ :=
    (mem_dyadicFactorSearch_iff _ _ _ _ _ _ _ _ hk).mp original
  have posD : 0 < (2:ℕ)^(k₀-1) := Nat.pow_pos (by decide)
  have bound := exponent_le_residualMax posD length ((residual_dyadic_balance_iff hk ha).mp balance)
  have cop := successors_coprime_of_sorted_odd_primes S.sort
    (fun p hp => primes p (by simpa using hp)) S.sortedLT_sort.pairwise
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  simp only [fiveSlice5911, if_pos ha, List.mem_map]
  refine ⟨S.sort, ?_, rfl⟩
  exact mem_successorSearch5911_of_balance (Nat.zero_lt_succ _) length allowed ordered cop balance

end ResidualEffectiveBound
