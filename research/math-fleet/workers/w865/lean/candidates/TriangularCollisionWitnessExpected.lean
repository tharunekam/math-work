import OMAStatements.S_oeis_a392775
import Mathlib.Tactic

def W865Expected : Prop :=
  ∀ (x r : ℕ), 0 < x → ∃ j : ℕ, 1 ≤ j ∧ j < x + r + 1 ∧
    (x + r + 1) * (x + r + 1 - 1) / 2 = j * (j - 1) / 2 + x * (2 * r + 1)
