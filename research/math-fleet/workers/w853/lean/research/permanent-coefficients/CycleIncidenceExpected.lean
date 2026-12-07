import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin k)),
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) =
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
      ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i))
