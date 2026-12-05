module

prelude
public import Init.Omega

public section
namespace A154258.Block

/-- For any positive-shift representation inside a gap, the prime summand
cannot exceed the left endpoint.  The argument applies to any predicate P. -/
theorem gap_forces_shift {P : Nat → Prop} {p q n r c : Nat}
    (gap : ∀ z, p < z → z < q → ¬ P z) (hn : n ≤ q)
    (hr : P r) (hc : 0 < c) (he : r+c=n) : n ≤ p+c := by
  cases Nat.lt_or_ge p r with
  | inl h => exact (gap r h (by omega) hr).elim
  | inr h => omega

/-- A shift from the left endpoint landing within the gap is already
the least possible admissible shift, even allowing every positive shift. -/
theorem least_shift_in_gap {P admissible : Nat → Prop} {p q c : Nat}
    (hp : P p) (gap : ∀ z, p < z → z < q → ¬ P z)
    (hc : admissible c) (hpos : ∀ d, admissible d → 0 < d)
    (hfit : p+c ≤ q) :
    (∃ r, P r ∧ r+c=p+c) ∧ admissible c ∧
      ∀ r d, P r → admissible d → r+d=p+c → c ≤ d := by
  refine ⟨⟨p,hp,rfl⟩,hc,?_⟩
  intro r d hr hd he
  have h := gap_forces_shift gap hfit hr (hpos d hd) he
  omega

/-- Every input from p+h to the right endpoint forces shift at least h. -/
theorem block_inside_gap {P : Nat → Prop} {p q h : Nat}
    (gap : ∀ z, p < z → z < q → ¬ P z) :
    ∀ n, p+h ≤ n → n ≤ q → ∀ r d, P r → 0 < d → r+d=n → h ≤ d := by
  intro n hlow hhigh r d hr hd he
  have h := gap_forces_shift gap hhigh hr hd he
  omega

end A154258.Block

#print axioms A154258.Block.least_shift_in_gap
#print axioms A154258.Block.block_inside_gap
