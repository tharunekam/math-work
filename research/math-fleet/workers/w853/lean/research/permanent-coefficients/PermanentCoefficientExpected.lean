import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    (Matrix.of (fun i j : Fin n => Polynomial.C c - Polynomial.X * Polynomial.C (B i j))).permanent.coeff k =
      (((n-k).factorial : ℝ) / (k.factorial : ℝ)) * c ^ (n-k) * (-1 : ℝ) ^ k *
        ∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i)
