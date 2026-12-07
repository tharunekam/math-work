import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {n : ℕ} (r : Fin n ≃ Fin n) (p x e w : Fin n → ℝ) (D c : ℝ),
    (∀ j, p (r j) = D - p j) → (∀ j, x (r j) = x j) → (∑ j, e j) = 0 →
      2 * (∑ j, p j * x j) = D * (∑ j, x j) ∧
        (∑ j, e j * w j) ^ 2 ≤ (∑ j, e j ^ 2) * (∑ j, (w j - c) ^ 2)
