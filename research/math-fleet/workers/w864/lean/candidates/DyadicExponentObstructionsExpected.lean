import OMAStatements.S_mse_3336724
import Mathlib.FieldTheory.Finite.Basic

def W864Expected : Prop :=
    ∀ m : ℕ, ∀ q : ℕ, q ∈ ([3,5,11] : List ℕ) →
      ¬ (3 ^ ((2 ^ (q * (2*m+1))) ^ 4) ≡ 1 [MOD (2 ^ (q * (2*m+1))) ^ 4 + 1])
