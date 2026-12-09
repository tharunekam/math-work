import TenFactorProgressionResidues
import TenFactorSampleCollisions
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A154258.TenFactorProgressions

open TenFactorSampleValues TenFactorSampleCollisions TenFactorProgressionResidues

/-- Every sufficiently long odd-modulus progression with at most nine prime factors
contains a repeated odd-prime witness with both original admissibility conditions. -/
theorem repeated_witness_above (modulus inputResidue : Nat)
    (odd_modulus : Odd modulus) (few_factors : modulus.primeFactors.card ≤ 9)
    (bound : Nat) :
    ∃ n p s t b u : Nat,
      bound < n ∧ 450 < n ∧ n % modulus = inputResidue % modulus ∧
      p.Prime ∧ Odd p ∧
      Admissible s t ∧ Admissible b u ∧ (s ≠ b ∨ t ≠ u) ∧
      p + Nat.fib s + Nat.fib t ^ 2 = n ∧
      p + Nat.fib b + Nat.fib u ^ 2 = n := by
  obtain ⟨index, member, residual, coprime, residue_eq⟩ :=
    exists_unit_sample modulus inputResidue odd_modulus few_factors
  have nonzero : modulus ≠ 0 := by
    obtain ⟨k, equation⟩ := odd_modulus
    omega
  obtain ⟨p, large_prime, is_prime, congruent⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max bound 450 + 2) nonzero coprime
  have odd_prime : Odd p := is_prime.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨s, t, b, u, first, second, distinct, first_eq, second_eq⟩ :=
    sample_collision index member
  have prime_mod : p % modulus = residual % modulus := congruent
  have input_mod : (p + values index) % modulus = inputResidue % modulus := by
    calc
      (p + values index) % modulus = (residual + values index) % modulus := by
        simp only [Nat.add_mod, prime_mod]
      _ = inputResidue % modulus := residue_eq
  refine ⟨p + values index, p, s, t, b, u, ?_, ?_, input_mod,
    is_prime, odd_prime, first, second, distinct, ?_, ?_⟩
  · have lower := le_max_left bound 450
    omega
  · have lower := le_max_right bound 450
    omega
  · simpa only [Nat.add_assoc] using congrArg (fun shift => p + shift) first_eq
  · simpa only [Nat.add_assoc] using congrArg (fun shift => p + shift) second_eq

/-- Uniform uniqueness for appearing odd primes across an odd-modulus progression
forces at least ten distinct prime factors. -/
theorem ten_factors_of_uniform_uniqueness (modulus inputResidue : Nat)
    (odd_modulus : Odd modulus)
    (unique : ∀ n p s t b u : Nat,
      450 < n → n % modulus = inputResidue % modulus →
      p.Prime → Odd p →
      Admissible s t → Admissible b u →
      p + Nat.fib s + Nat.fib t ^ 2 = n →
      p + Nat.fib b + Nat.fib u ^ 2 = n →
      s = b ∧ t = u) :
    10 ≤ modulus.primeFactors.card := by
  by_contra too_few
  have few_factors : modulus.primeFactors.card ≤ 9 := by omega
  obtain ⟨n, p, s, t, b, u, _, large, congruent, is_prime, odd_prime,
    first, second, distinct, one, two⟩ :=
    repeated_witness_above modulus inputResidue odd_modulus few_factors 450
  have same := unique n p s t b u large congruent is_prime odd_prime
    first second one two
  rcases distinct with different | different
  · exact different same.1
  · exact different same.2

#print axioms repeated_witness_above
#print axioms ten_factors_of_uniform_uniqueness

end A154258.TenFactorProgressions
