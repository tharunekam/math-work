import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (rank envelope score : Fin n → ℝ) (slope tolerance : ℝ),
    Monovary rank envelope →
    (∀ k, |score k - (slope * rank k + envelope k)| ≤ tolerance) →
    slope / 2 * (∑ k, (rank k - rank (p k))^2) - tolerance * (∑ k, |rank k - rank (p k)|)
      ≤ ∑ k, (rank k - rank (p k)) * score k
