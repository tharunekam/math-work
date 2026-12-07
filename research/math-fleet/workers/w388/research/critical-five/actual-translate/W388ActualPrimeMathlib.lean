import W388ActualPrime
import RichardsPrimeRows

namespace W388Actual

theorem translated_prime_cover_mathlib : ∀ j < 41999, ∃ p : ℕ,
    p.Prime ∧ p ≤ 100000 ∧ (p%5 = 2 ∨ p%5 = 3) ∧ p ∣ origin+j := by
  intro j bound
  obtain ⟨p,prime,le,cls,divisor⟩ := translated_prime_cover j bound
  exact ⟨p,(WheelRichards.primeFactor_iff_prime p).mp prime,le,cls,divisor⟩

#print axioms translated_prime_cover_mathlib

end W388Actual
