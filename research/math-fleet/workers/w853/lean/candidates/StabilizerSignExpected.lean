import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def W853Expected : Prop :=
  ∀ {k n : ℕ} (f : Fin k → Fin n),
    (∑ σ : Equiv.Perm (Fin k),
      if f ∘ σ = f then (Equiv.Perm.sign σ : ℤ) else 0) =
      if Function.Injective f then 1 else 0
