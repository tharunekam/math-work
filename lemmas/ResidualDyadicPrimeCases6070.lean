import Mathlib.Data.Nat.Prime.Basic
import ResidualFinsetSearch6070
import ResidualDyadicCases6070

/-! Four-factor odd-prime cases of the stripped Euler equation. -/

namespace ResidualEffectiveBound

/-- Exact restricted balance with at most four distinct odd primes. -/
def fourPrimeResidual (N k₀ a : ℕ) (S : Finset ℕ) : Prop :=
  k₀ ≤ a + 1 ∧ S.card ≤ 4 ∧ (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧
    (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p

private theorem oddPrime_passes {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    3 ≤ p ∧ candidateOddFactor p = true := by
  have sieve (d : ℕ) (hd : 1 < d) : p = d ∨ p % d ≠ 0 := by
    by_cases h : p % d = 0
    · left
      have eqn := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact Or.inr h
  have two := hp.two_le
  refine ⟨by omega, ?_⟩
  simpa [candidateOddFactor, hp.mod_two_eq_one_iff_ne_two.mpr odd] using
    (show (p = 3 ∨ p % 3 ≠ 0) ∧ (p = 5 ∨ p % 5 ≠ 0) from
      ⟨sieve 3 (by decide), sieve 5 (by decide)⟩)

private theorem primeWitness_mem {N k₀ a : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k₀) (h : fourPrimeResidual N k₀ a S) :
    (a, S) ∈ dyadicFinsetSearch candidateOddFactor 4 N k₀ 3 := by
  obtain ⟨ha, size, primes, eqn⟩ := h
  apply (mem_dyadicFinsetSearch_iff _ _ _ _ _ _ _ hk).mpr
  exact ⟨ha, size, fun p hp => oddPrime_passes (primes p hp).1 (primes p hp).2, eqn⟩

private theorem no_prime_witness_of_empty {N k₀ a : ℕ} {S : Finset ℕ} (hk : 1 ≤ k₀)
    (empty : dyadicFactorSearch candidateOddFactor 1 4 N k₀ 3 = []) :
    ¬ fourPrimeResidual N k₀ a S := by
  intro h
  have e := primeWitness_mem hk h
  simp [dyadicFinsetSearch, empty] at e

/-- The stripped case `N = 41, k₀ = 6` needs at least five residual odd primes. -/
theorem no_four_prime_residual_41 (a : ℕ) (S : Finset ℕ) : ¬ fourPrimeResidual 41 6 a S :=
  no_prime_witness_of_empty (by decide) four_slots_41

/-- The stripped case `N = 53, k₀ = 6` needs at least five residual odd primes. -/
theorem no_four_prime_residual_53 (a : ℕ) (S : Finset ℕ) : ¬ fourPrimeResidual 53 6 a S :=
  no_prime_witness_of_empty (by decide) four_slots_53

/-- The stripped case `N = 31, k₀ = 5` needs at least five residual odd primes. -/
theorem no_four_prime_residual_31 (a : ℕ) (S : Finset ℕ) : ¬ fourPrimeResidual 31 5 a S :=
  no_prime_witness_of_empty (by decide) four_slots_31

/-- At `N = 7, k₀ = 3` the one four-slot odd-prime witness has exponent 6
and support exactly 3, 5, 13. -/
theorem four_prime_residual_7_iff (a : ℕ) (S : Finset ℕ) :
    fourPrimeResidual 7 3 a S ↔ a = 6 ∧ S = {3, 5, 13} := by
  constructor
  · intro h
    have e := primeWitness_mem (by decide) h
    simpa [dyadicFinsetSearch, four_slots_7] using e
  · rintro ⟨rfl, rfl⟩
    unfold fourPrimeResidual
    decide

end ResidualEffectiveBound
