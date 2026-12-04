import Mathlib

def W28Expected : Prop :=
  ∀ m : ℕ,
    (Squarefree m ∧
      (∀ p ∈ m.primeFactors, ∃ e : ℕ, p - 1 = 2 ^ e) ∧
      3 * m < 4 * Nat.totient m ∧
      (∀ p ∈ m.primeFactors, p * (4 * Nat.totient m - 3 * m) < 4 * Nat.totient m)) ↔
    m = 1 ∨ m = 5 ∨ m = 85 ∨ m = 21845 ∨ m = 1431655765
