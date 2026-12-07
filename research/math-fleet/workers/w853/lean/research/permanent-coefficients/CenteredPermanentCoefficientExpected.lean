import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (hk : k ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0),
    (Polynomial.C ((n : ℝ) ^ n / (n.factorial : ℝ)) *
      (Matrix.of (fun i j : Fin n =>
        Polynomial.C ((n : ℝ)⁻¹) - Polynomial.X * Polynomial.C (B i j))).permanent).coeff k =
      ((n : ℝ) ^ k / (n.descFactorial k : ℝ)) * ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, σ i ≠ i),
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => ∀ i, τ i ≠ i),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
        ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
        ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
          ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i))
