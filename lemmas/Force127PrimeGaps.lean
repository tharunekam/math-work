import Force127InitialCases

/-!
# The first possible primes on each force-127 branch

For every excluded prime in a finite initial interval, its successor has a
prime divisor below the current support bound. The original product balance
puts this divisor in the support. On the branch where 107 has been removed,
the divisor also differs from 107.
-/

open scoped BigOperators

namespace Force127PrimeGaps

private def factorsWithout107 : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 43, 53, 59, 71, 83, 97, 139, 157}

private def factorsWith107 : Finset ℕ :=
  {5, 7, 11, 13, 23, 29, 53, 59, 67, 71, 83, 157, 199, 211}

private theorem factorsWithout107_spec : ∀ q ∈ factorsWithout107,
    q.Prime ∧ q < 191 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

private theorem factorsWith107_spec : ∀ q ∈ factorsWith107,
    q.Prime ∧ q < 281 ∧ q ≠ 107 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem without107_table : ∀ r : Fin 383, r.val.Prime → 191 ≤ r.val →
    r.val = 191 ∨ r.val = 281 ∨ ∃ q ∈ factorsWithout107, q ∣ r.val + 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem with107_table : ∀ r : Fin 431, r.val.Prime → 281 ≤ r.val →
    r.val = 281 ∨ r.val = 383 ∨ ∃ q ∈ factorsWith107, q ∣ r.val + 1 := by
  decide +kernel

/-- If 127 is absent, each initial support has only two possible primes
below its next cutoff. -/
theorem initial_prime_gaps (p : ℕ) (hp : p.Prime) (big : 2 ^ 200 ≤ p)
    (hmod : p % 3 = 2) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) (missing : 127 ∉ R) :
    (107 ∉ R ∧ ∀ r ∈ R, r < 383 → r = 191 ∨ r = 281) ∨
    (107 ∈ R ∧ ∀ r ∈ R.erase 107, r < 431 → r = 281 ∨ r = 383) := by
  rcases Force127InitialCases.support_dichotomy p hp big hmod R primes balance missing with
    ⟨absent, lower⟩ | ⟨member, lower, _⟩
  · left
    refine ⟨absent, ?_⟩
    intro r hr small
    rcases without107_table ⟨r, small⟩ (primes r hr).1 (lower r hr) with
      eq | eq | ⟨q, hq, dvd⟩
    · exact Or.inl eq
    · exact Or.inr eq
    · obtain ⟨prime, low, odd, coprime⟩ := factorsWithout107_spec q hq
      have mem := Force127InitialCases.FleetFiniteExclusions.prime_factor_succ_mem
        p R (fun s hs => (primes s hs).1) balance hr prime odd coprime dvd
      exact ((Nat.not_le_of_lt low) (lower q mem)).elim
  · right
    refine ⟨member, ?_⟩
    intro r hr small
    have hrR := Finset.mem_of_mem_erase hr
    rcases with107_table ⟨r, small⟩ (primes r hrR).1 (lower r hr) with
      eq | eq | ⟨q, hq, dvd⟩
    · exact Or.inl eq
    · exact Or.inr eq
    · obtain ⟨prime, low, ne, odd, coprime⟩ := factorsWith107_spec q hq
      have mem := Force127InitialCases.FleetFiniteExclusions.prime_factor_succ_mem
        p R (fun s hs => (primes s hs).1) balance hrR prime odd coprime dvd
      exact ((Nat.not_le_of_lt low) (lower q (Finset.mem_erase.mpr ⟨ne, mem⟩))).elim

end Force127PrimeGaps
