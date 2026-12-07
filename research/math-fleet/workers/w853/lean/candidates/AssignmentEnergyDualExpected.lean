import OMAStatements.S_oeis_a085807
import Mathlib.Tactic

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {k : ℕ} (p : Equiv.Perm (Fin k)) (price displacement : Fin k → Fin k → ℤ)
    (row column : Fin k → ℤ) (initial used limit multiplier : ℤ),
    0 ≤ multiplier → used + (∑ i, displacement i (p i)) ≤ limit →
    (∀ i j, row i + column j ≤ price i j + multiplier * displacement i j) →
    initial + (∑ i, row i) + (∑ j, column j) + multiplier * (used - limit) ≤
      initial + (∑ i, price i (p i))
