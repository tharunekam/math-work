import OMAStatements.S_mse_3336724
import Mathlib.Tactic

def W864Expected : Prop :=
  ∀ (g m d e s : ℤ), 0 < g → 0 < s → s ≤ g → 1 < d → 1 < e →
    d * e = g * m + 1 → g ∣ d - 1 → g ∣ m - s →
    (g + 1)^2 ≤ g * m + 1 ∧ g^2 * (s - 1) + g * s ≤ g * m
