import OMAStatements.S_oeis_a085807
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators

def W853Expected : Prop :=
    (∀ (k : ℕ) (u v : ℕ → ℝ), (∀ j < k, v j ≤ u j) → (∀ j < k, v j ≤ u (j + 1)) →
    ((k : ℝ) + 1) * (∑ j ∈ Finset.range k, v j) ≤
      (k : ℝ) * (∑ j ∈ Finset.range (k + 1), u j)) ∧
    (∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (rank envelope score : Fin n → ℝ) (slope tolerance : ℝ),
    Monovary rank envelope →
    (∀ k, |score k - (slope * rank k + envelope k)| ≤ tolerance) →
    slope / 2 * (∑ k, (rank k - rank (p k))^2) - tolerance * (∑ k, |rank k - rank (p k)|)
      ≤ ∑ k, (rank k - rank (p k)) * score k) ∧
    (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x q : Fin n → ℝ) (K : ℝ),
    (∀ i j, |q i - q j| ≤ K * |x i - x j|) →
    |∑ i, (x (σ i) - x i) * q i| ≤ K / 2 * ∑ i, (x (σ i) - x i) ^ 2)
