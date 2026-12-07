import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n → ℤ) (C : ℤ),
    Monovary a b →
      C + (∑ j, (a j - b j) ^ 2) ≤ C + (∑ j, (a j - b (p j)) ^ 2) ∧
      (C + (∑ j, (a j - b j) ^ 2) = C + (∑ j, (a j - b (p j)) ^ 2) ↔
        Monovary a (b ∘ p))
