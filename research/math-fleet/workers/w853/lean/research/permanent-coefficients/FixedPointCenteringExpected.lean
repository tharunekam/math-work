import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0)
    (σ τ : Equiv.Perm (Fin k))
    (hfix : (∃ a, σ a = a) ∨ (∃ a, τ a = a)),
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) = 0
