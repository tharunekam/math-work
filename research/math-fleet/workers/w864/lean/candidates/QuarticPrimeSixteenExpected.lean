import OMAStatements.S_mse_3336724
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

def W864Expected : Prop :=
  ∀ (p l s : ℕ), p.Prime → l.Prime → 2 < l → p % l = 1 →
    p ∣ (2 ^ s * l) ^ 4 + 1 → p % 16 = 1
