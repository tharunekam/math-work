prelude
import Cases59
import IntegerWitness59

namespace Fleet687.Exact59

/-- An assignment of one residue for each prime at most 59 can cover the
whole initial interval of length `h` exactly when its length is at most 117. -/
theorem cover_iff_length_le_117 (h : Nat) :
    (∃ a : Nat → Nat, ∀ m : Nat, 1 ≤ m → m ≤ h →
      ∃ p : Nat, p ≤ 59 ∧ primeByDivisors p ∧ m % p = a p % p) ↔ h ≤ 117 := by
  constructor
  · rintro ⟨a, cover⟩
    by_cases hle : h ≤ 117
    · exact hle
    · apply False.elim
      apply no_cover_from_primes
      refine ⟨a, ?_⟩
      intro m positive bounded
      obtain ⟨p, small, prime, hit⟩ := cover m positive (by omega)
      refine ⟨p, ?_, hit⟩
      change p ∈ listed
      exact (listed_iff_small_prime p).mpr ⟨small, prime⟩
  · intro hle
    obtain ⟨a, cover⟩ := lower_117_by_prime_divisors
    exact ⟨a, fun m positive bounded => cover m positive (Nat.le_trans bounded hle)⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.cover_iff_length_le_117
