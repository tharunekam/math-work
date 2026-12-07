import OMAStatements.S_mse_3336724
import Mathlib

def W864Expected : Prop :=
  ∀ (F R U Q : ℕ → ℤ) (g d r : ℤ) (T : ℕ),
    0 < r → r < g → 0 ≤ d →
    (∀ t, R t = r + g * Q t) →
    (∀ t, (g * d) ^ 2 * F t = R t ^ 2 + U t) →
    (∀ t, T ≤ t → 0 < R t) →
    (∀ t, T ≤ t → |U t| < min r (g - r) * R t) →
    ∀ t k : ℕ, T ≤ t → F t ≠ (k : ℤ) ^ 2
