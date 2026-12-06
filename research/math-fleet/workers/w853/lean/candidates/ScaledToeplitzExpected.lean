import OMAStatements.S_oeis_a085807
import Mathlib.Data.Real.Basic

open scoped BigOperators
open OMA.S_oeis_a085807

def W853Expected : Prop :=
    ∀ (n : ℕ) (f : ℕ → ℕ) (r c : Fin n → ℝ), (∀ i, 0 < r i) → (∀ i, 0 < c i) →
      ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (r i * (toeplitzMatrix n id i (σ i) : ℝ) * c (σ i))) ≤
       (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (r i * (toeplitzMatrix n f i (σ i) : ℝ) * c (σ i))) ↔
       a n ≤ matrixPerm (toeplitzMatrix n f))
