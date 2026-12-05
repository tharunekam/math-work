import Mathlib

def W28Expected : Prop :=
  (∀ n : ℕ, Nat.totient n ∣ n + 1 → Nat.Coprime n (Nat.totient n) ∧ Squarefree n) ∧
  (∀ n : ℕ, 2 < n → Nat.totient n ∣ n + 1 → n % 2 = 1) ∧
  (∀ n p : ℕ, Nat.totient n ∣ n + 1 → Nat.Prime p → p ∣ n → (p - 1) ∣ n + 1) ∧
  (∀ n : ℕ, n < 25 →
    (Nat.totient n ∣ n + 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 15)) ∧
  (∀ n : ℕ, 2 < n → Nat.totient n ∣ n + 1 → 25 * n ≤ 72 * Nat.totient n →
    2 * Nat.totient n = n + 1) ∧
  (∀ m : ℕ, (2 * Nat.totient (3 * m) = 3 * m + 1) ↔
    (4 * Nat.totient m = 3 * m + 1)) ∧
  (∀ n : ℕ, (3 ∣ n ∧ 2 * Nat.totient n = n + 1) ↔
    ∃! m : ℕ, n = 3 * m ∧ 4 * Nat.totient m = 3 * m + 1)
