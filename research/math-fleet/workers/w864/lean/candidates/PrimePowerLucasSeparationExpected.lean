import OMAStatements.S_mse_3336724
import Mathlib.Tactic

def W864Expected : Prop :=
    ∀ (p a g x y : ℕ), p.Prime → 3 ≤ x → 3 ≤ y → Nat.gcd x y ∣ 2 →
      g * x * y ≠ p ^ a
