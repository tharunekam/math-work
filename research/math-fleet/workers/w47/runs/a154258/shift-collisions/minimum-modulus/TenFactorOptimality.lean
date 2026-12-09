import TenFactorProgressions
import MixedParityUnique

namespace A154258.TenFactorOptimality

open TenFactorSampleCollisions TenFactorProgressions

abbrev UniformUnique (modulus inputResidue : Nat) : Prop :=
  ∀ n p s t b u : Nat,
    450 < n → n % modulus = inputResidue % modulus →
    p.Prime → Odd p →
    Admissible s t → Admissible b u →
    p + Nat.fib s + Nat.fib t ^ 2 = n →
    p + Nat.fib b + Nat.fib u ^ 2 = n →
    s = b ∧ t = u

/-- The original mixed-parity modulus has exactly ten distinct odd prime factors. -/
theorem example_factors :
    Odd MinimumPeriod.MixedParity.modulus ∧
    MinimumPeriod.MixedParity.modulus.primeFactors.card = 10 := by
  decide +kernel

theorem example_uniform_uniqueness :
    UniformUnique MinimumPeriod.MixedParity.modulus MinimumPeriod.MixedParity.residue := by
  intro n p s t b u _ congruent is_prime odd_prime first second one two
  have exact_residue :
      n % MinimumPeriod.MixedParity.modulus = MinimumPeriod.MixedParity.residue := by
    simpa only [MinimumPeriod.MixedParity.modulus, MinimumPeriod.MixedParity.residue] using congruent
  have first_parity : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1 := by
    rcases first.2.2 with left | right
    · left
      obtain ⟨k, equation⟩ := left
      omega
    · right
      obtain ⟨k, equation⟩ := right
      omega
  have second_parity : Nat.fib b % 2 = 1 ∨ Nat.fib u % 2 = 1 := by
    rcases second.2.2 with left | right
    · left
      obtain ⟨k, equation⟩ := left
      omega
    · right
      obtain ⟨k, equation⟩ := right
      omega
  exact MinimumPeriod.MixedParity.unique_prime_indices is_prime odd_prime exact_residue
    (by have lower := first.1; omega) (by have lower := first.2.1; omega)
    (by have lower := second.1; omega) (by have lower := second.2.1; omega)
    first_parity second_parity one two

/-- Ten is the least number of distinct factors of an odd modulus supporting uniform uniqueness. -/
theorem exactly_ten_factors :
    (∃ modulus inputResidue : Nat,
      Odd modulus ∧ modulus.primeFactors.card = 10 ∧ UniformUnique modulus inputResidue) ∧
    (∀ modulus inputResidue : Nat,
      Odd modulus → UniformUnique modulus inputResidue → 10 ≤ modulus.primeFactors.card) := by
  constructor
  · exact ⟨MinimumPeriod.MixedParity.modulus, MinimumPeriod.MixedParity.residue,
      example_factors.1, example_factors.2, example_uniform_uniqueness⟩
  · intro modulus inputResidue odd_modulus unique
    exact ten_factors_of_uniform_uniqueness modulus inputResidue odd_modulus unique

#print axioms example_factors
#print axioms example_uniform_uniqueness
#print axioms exactly_ten_factors

end A154258.TenFactorOptimality
