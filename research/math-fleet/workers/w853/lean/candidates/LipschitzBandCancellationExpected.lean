import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x q : Fin n → ℝ) (K : ℝ),
    (∀ i j, |q i - q j| ≤ K * |x i - x j|) →
    |∑ i, (x (σ i) - x i) * q i| ≤ K / 2 * ∑ i, (x (σ i) - x i) ^ 2
