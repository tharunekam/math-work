import Mathlib

def W28Expected : Prop :=
  ∀ (n : ℕ), Squarefree n →
    ((¬ 3 ∣ n) → (Nat.totient n % 3 = 0 ∨ Nat.totient n % 3 = 1) ∧
      ((4 : ℤ) * (Nat.totient n : ℤ) - 3 * (n : ℤ)) % 3 ≠ 2) ∧
    ((4 : ℤ) * (Nat.totient n : ℤ) - 3 * (n : ℤ) = -1 ↔ n = 3) ∧
    (2 * n < 3 * Nat.totient n → Odd n ∧ (¬ 3 ∣ n) ∧
      ((¬ (3 : ℤ) ∣ (4 * (Nat.totient n : ℤ) - 3 * (n : ℤ))) →
        (4 * (Nat.totient n : ℤ) - 3 * (n : ℤ)) % 6 = 1 ∧
        (4 * (Nat.totient n : ℤ) - 3 * (n : ℤ) < 0 →
         4 * (Nat.totient n : ℤ) - 3 * (n : ℤ) ≤ -5)))
