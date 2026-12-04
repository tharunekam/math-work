import Mathlib

def W28Expected : Prop :=
  ∀ (m base exponent : ℕ),
    2 ≤ base → 2 ≤ exponent →
    4 * Nat.totient m = 3 * m + 1 →
    3 * m + 1 = base ^ exponent →
    ∀ p : ℕ, Nat.Prime p → p ∣ exponent → p ∣ base
