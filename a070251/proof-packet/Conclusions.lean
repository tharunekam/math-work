import Squarefree
import Divisibility
import Semiprime
import KnownCounterexample

namespace A070251

/-- Above nine, the input divides the product exactly in the conjectured cases. -/
theorem divisibility_iff (n : ℕ) (hn : 9 < n) :
    n ∣ a n ↔ ¬ Nat.Prime n ∧
      ¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hp
      rw [a_of_prime hp] at h
      have hle : n ≤ 1 := Nat.le_of_dvd (by decide) h
      omega
    · rintro ⟨p, hp, _, rfl⟩
      exact prime_not_dvd_twice_prime hp ((dvd_mul_left p 2).trans h)
  · rintro ⟨hp, hexc⟩
    exact composite_dvd_unrelated_factorial n hn hp hexc

/-- The precise conjectures in De Vlieger's January 2025 comments, with the
previously refuted powerful-value claim assigned its known negative answer. -/
theorem source_conjectures_resolved :
    (¬ (∀ n : ℕ, 1 < a n → IsPowerful (a n) → a n = 4)) ∧
    (∀ n : ℕ, 1 < a n → Squarefree (a n) → a n = 6) ∧
    a 8 = 6 ∧ a 9 = 6 ∧ Squarefree (6 : ℕ) ∧
    (∀ n : ℕ, 9 < n → ¬ Nat.Prime n →
      (¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p) → n ∣ a n) ∧
    (∀ n : ℕ, 0 < a n ∧ ∀ p q : ℕ,
      Nat.Prime p → Nat.Prime q → q ≤ p → p ∣ a n → q ∣ a n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 < p →
      1 < Nat.gcd (2 * p) (a (2 * p)) ∧
      ¬ UniqueFactorizationMonoid.radical (2 * p) ∣ a (2 * p) ∧
      ¬ UniqueFactorizationMonoid.radical (a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ a (2 * p)) := by
  exact ⟨known_powerful_clause_false, squarefree_clause, a_eight, a_nine, six_squarefree,
    composite_dvd_unrelated_factorial, prime_support_initial_segment,
    fun p hp h3p => twice_prime_conjectures hp h3p⟩

end A070251
