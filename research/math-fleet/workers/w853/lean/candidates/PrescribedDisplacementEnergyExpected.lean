import OMAStatements.S_oeis_a085807

open scoped BigOperators

def W853Expected : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (a : Fin n → ℤ),
    let d := fun i => a (p i) - a i
    (∀ S : Finset (Fin n), (∑ i ∈ S, (d i)^2) + |∑ i ∈ S, d i| ≤ ∑ i, (d i)^2) ∧
    (∀ j : Fin n, |d j| * (|d j| + 1) ≤ ∑ i, (d i)^2)
