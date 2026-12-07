import OMAStatements.S_oeis_a085807

open scoped BigOperators

def W853Expected : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ p : Equiv.Perm (Fin m),
    (∀ j : ℕ, j < m - 1 → ∃ x : Fin m, x.val ≤ j ∧ j < (p x).val) →
    4 * m ≤ (∑ x : Fin m, ((↑(p x) - x.val) + (x.val - ↑(p x))) ^ 2) + 6
