import OMAStatements.S_oeis_a085807

open scoped BigOperators
open OMA.S_oeis_a085807

def W853Expected : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), f 0 = 0 →
    Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    ∃ p : Equiv.Perm (Fin n), (∀ i : Fin n, (p i).val = f i.val) ∧
      (((∀ i : Fin n, p i = i) ∧ toeplitzMatrix n f = toeplitzMatrix n id) ∨
        ∃ k : ℤ, 0 < k ∧ (∑ i : Fin n, (((p i).val : ℤ) - (i.val : ℤ)) ^ 2) = 2 * k)
