import OMAStatements.S_mse_3336724
import Mathlib.FieldTheory.Finite.Basic

def W864Expected : Prop :=
  ∀ (x n b p : ℕ), Nat.Coprime x n → Nat.Coprime (Nat.totient n) p →
    (x ^ ((b * p) ^ 4) ≡ 1 [MOD n] ↔ x ^ (b ^ 4) ≡ 1 [MOD n])
