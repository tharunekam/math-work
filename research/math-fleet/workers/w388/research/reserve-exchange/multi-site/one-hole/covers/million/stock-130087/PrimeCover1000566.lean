prelude
import PrimeProgressions
import BitNumerical1000566

namespace W388BitNumerical1000566

/-- The one common family of prime classes covers every integer from 1 to 1000565. -/
theorem prime_class_cover :
    ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ 1000565 →
      ∃ p, p ≤ 130087 ∧ W388PrimeProgressions.PrimeByDivisors p ∧ n%p = b p%p :=
  W388PrimeProgressions.cover_of_small_divisors small_divisors

end W388BitNumerical1000566
#print axioms W388BitNumerical1000566.prime_class_cover
