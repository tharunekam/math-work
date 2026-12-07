import Mathlib

def W853Expected : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (width : ℝ),
    (∑ i : Fin n, 2 * (width - a i) * (a (p i) - a i)) =
      ∑ i : Fin n, (a (p i) - a i) ^ 2
