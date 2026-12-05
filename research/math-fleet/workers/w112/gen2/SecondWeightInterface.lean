import OddCofaceCount

namespace W112.SecondWeight

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

def star {m : ℕ} (n : ℕ) (r : Face m) : Family m :=
  Finset.univ.filter (fun t => t.card=n+1 ∧ r ⊆ t)

/-- The first two possible supports of a nonzero binary coboundary, including
the geometric shape in the second-weight equality case. -/
def Classification (m n : ℕ) : Prop :=
  ∀ W : Family m, (∀ r ∈ W, r.card=n) → (W112.oddCofaces n W).Nonempty →
    (W112.oddCofaces n W).card ≤ 2*(m-n)-2 →
    (∃ r : Face m, r.card=n ∧ W112.oddCofaces n W=star n r) ∨
    ∃ r s : Face m, r.card=n ∧ s.card=n ∧ r≠s ∧ (r ∪ s).card=n+1 ∧
      (W112.oddCofaces n W).card=2*(m-n)-2 ∧
      W112.oddCofaces n W=((star n r \ star n s) ∪ (star n s \ star n r))

end W112.SecondWeight
