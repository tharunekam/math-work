prelude
import PrimeProgressions
import BitNumerical838310

namespace W388BitNumerical838310

/-- The one common family of prime classes covers every integer from 1 to 838309. -/
theorem prime_class_cover :
    ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ 838309 →
      ∃ p, p ≤ 128959 ∧ W388PrimeProgressions.PrimeByDivisors p ∧ n%p = b p%p :=
  W388PrimeProgressions.cover_of_small_divisors small_divisors

end W388BitNumerical838310
#print axioms W388BitNumerical838310.prime_class_cover
