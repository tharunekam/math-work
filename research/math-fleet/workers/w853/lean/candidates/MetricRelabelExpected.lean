import OMAStatements.S_oeis_a085807

open OMA.S_oeis_a085807

abbrev W853Expected : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
    (∀ i j : Fin n, Int.natAbs (((e i).val : ℤ) - ((e j).val : ℤ)) ≤
       f (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))) →
    a n ≤ matrixPerm (toeplitzMatrix n f)
