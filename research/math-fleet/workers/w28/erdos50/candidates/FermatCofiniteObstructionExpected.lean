import Mathlib

def W28Expected : Prop :=
  ∀ (D P H a : ℕ), ¬ 3 ∣ D →
    (2 ^ (2 ^ 6 : ℕ) + 1 : ℕ) ∣ P →
    Nat.totient D = 2 ^ a * H → P * H ≠ 3 * D
