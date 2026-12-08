import Base17ProperDivisor
import Mathlib.Data.Nat.Prime.Defs

namespace Base17NotPrime

private theorem of_proper_divisor {n : Nat} (h : ∃ d, 1 < d ∧ d < n ∧ d ∣ n) : ¬ n.Prime := by
  rintro prime
  obtain ⟨d, lower, upper, divides⟩ := h
  rcases (Nat.dvd_prime prime).mp divides with eqn | eqn <;> omega

theorem not_prime512 : ¬ (Base17Fermat.cofactor 512).Prime :=
  of_proper_divisor Base17ProperDivisor.proper512

theorem not_prime1024 : ¬ (Base17Fermat.cofactor 1024).Prime :=
  of_proper_divisor Base17ProperDivisor.proper1024

end Base17NotPrime
