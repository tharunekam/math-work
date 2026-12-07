prelude
import PrimeProgressions
import BitNumerical769552

namespace W388BitNumerical769552

/-- The one common family of prime classes covers every integer from 1 to 769551. -/
theorem prime_class_cover :
    ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ 769551 →
      ∃ p, p ≤ 105533 ∧ W388PrimeProgressions.PrimeByDivisors p ∧ n%p = b p%p :=
  W388PrimeProgressions.cover_of_small_divisors small_divisors

end W388BitNumerical769552
#print axioms W388BitNumerical769552.prime_class_cover
