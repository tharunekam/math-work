import Common
import Mathlib.Data.Nat.Prime.Basic

namespace A070251

/-- This is the definition used in the existing canonical statement. -/
def IsPowerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- This counterexample was already published in canonical PR #30401 by @rexmhall09.
It is retained only to classify the original list of conjectures; it is not new work. -/
theorem known_value_at_35 : a 35 = 18522000000 := by decide

theorem known_powerful_at_35 : IsPowerful (a 35) := by
  rw [known_value_at_35]
  refine ⟨by decide, ?_⟩
  intro p hp hd
  have hfac : (18522000000 : ℕ) = 2^7 * 3^3 * 5^6 * 7^3 := by decide
  rw [hfac] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h | h) | h) | h
  · have heq : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 3 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 5 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 7 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide

theorem known_powerful_clause_false :
    ¬ (∀ n : ℕ, 1 < a n → IsPowerful (a n) → a n = 4) := by
  intro h
  have hh := h 35 (by rw [known_value_at_35]; decide) known_powerful_at_35
  rw [known_value_at_35] at hh
  contradiction

end A070251
