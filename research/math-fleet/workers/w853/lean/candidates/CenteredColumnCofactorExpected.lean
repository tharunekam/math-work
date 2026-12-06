import OMAStatements.S_oeis_a085807

open scoped BigOperators

def W853Expected : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n),
    (∑ a, A a b) = 1 →
    (∑ π : Equiv.Perm (Fin n), ∏ a, A a (π a)) ≠ 0 →
    (∑ a, A a b * (
      (∑ π : Equiv.Perm (Fin n), if π a = b then
        ∏ c ∈ Finset.univ.erase a, A c (π c) else 0) /
      (∑ π : Equiv.Perm (Fin n), ∏ c, A c (π c)) - 1 - A a b)) =
        -(∑ a, A a b ^ 2)
