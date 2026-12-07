import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factorization.Basic

def W864Expected : Prop :=
  (∀ (l x h C t : ℕ), x ≠ 0 → h ≠ 0 → C ≠ 0 → t ≠ 0 →
    ¬ l ∣ h → ¬ l ∣ C → x * h = C * t ^ 4 →
    Nat.factorization x l = 4 * Nat.factorization t l) ∧
  (∀ (d s e : ℕ), d * s ^ 2 = 9 ^ (e + 1) + 1 → d % 24 = 10)
