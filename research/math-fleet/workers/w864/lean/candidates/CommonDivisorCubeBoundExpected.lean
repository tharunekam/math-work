import OMAStatements.S_mse_3336724
import Mathlib.Tactic

def W864Expected : Prop :=
  ∀ (N g d e : ℤ), 0 < g → 1 < d → 1 < e → d*e=N+1 →
    g^2 ∣ N → g ∣ d-1 → g^3 ≤ N
