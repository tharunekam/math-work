import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ),
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i)) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
        if f ∘ σ = f ∧ g ∘ τ = g then
          (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
            ∏ i : Fin k, B (f i) (g i)
        else 0
