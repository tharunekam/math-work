import Mathlib

def W28Expected : Prop :=
  ∀ (child factor : ℕ), Nat.Prime factor → (
    (4 * Nat.totient child = 3 * child + 1 ∧ factor ∣ child ∧
      3 * child + 1 = (factor - 1) ^ 2) ↔
    ∃! parent : ℕ, 4 * Nat.totient parent = 3 * parent + 1 ∧
      factor = 3 * parent + 2 ∧ child = parent * factor)
