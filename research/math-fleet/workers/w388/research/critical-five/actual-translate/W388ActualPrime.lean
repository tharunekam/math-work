import W388Translated41999
import W388TranslatedPrime

namespace W388Actual

theorem translated_prime_cover : ∀ j < 41999, ∃ p : Nat,
    WheelRichards.PrimeFactor p ∧ p ≤ 100000 ∧
    (p%5 = 2 ∨ p%5 = 3) ∧ p ∣ origin+j := by
  intro j bound
  exact W388TranslatedPrime.prime_hit (translated_cover j bound)

#print axioms translated_prime_cover

end W388Actual
