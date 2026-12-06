import Mathlib.Tactic

namespace W868

universe u v w
variable {V : Type u} {I : Type v} {A : I → Type w}

/-- A bounded-active-coordinate representation admits a safe spoke assignment.
The coordinate palettes may overlap; only their upper bounds are relevant. -/
theorem safe_spokes_of_bounded_active_coordinates
    (rel : V → V → Prop) (c : V → V → ℕ)
    (coord : V → (i : I) → A i) (base : V → (i : I) → A i)
    (cap : I → ℕ)
    (sameBase : ∀ x y, rel x y → base x = base y)
    (bounded : ∀ x, ∃ b : ℕ, ∀ i, coord x i ≠ base x i → cap i < b)
    (edge : ∀ x y, rel x y →
      ∃ i, coord x i ≠ coord y i ∧ c x y ≤ cap i) :
    ∃ d : V → ℕ, ∀ x y, rel x y → ¬ (d x = c x y ∧ d y = c x y) := by
  classical
  choose d hd using bounded
  refine ⟨d, ?_⟩
  rintro x y hxy ⟨hx, hy⟩
  obtain ⟨i, different, hcap⟩ := edge x y hxy
  have hb : base x i = base y i := congrFun (sameBase x y hxy) i
  by_cases ex : coord x i = base x i
  · have ey : coord y i ≠ base y i := by
      intro eq
      exact different (ex.trans (hb.trans eq.symm))
    exact (Nat.not_lt_of_ge hcap) (hy ▸ hd y i ey)
  · exact (Nat.not_lt_of_ge hcap) (hx ▸ hd x i ex)

/-- Even infinitely many coordinate directions are harmless if each vertex
differs from its component reference in only finitely many places and each
direction uses a bounded palette. -/
theorem safe_spokes_of_finite_active_coordinates
    (rel : V → V → Prop) (c : V → V → ℕ)
    (coord : V → (i : I) → A i) (base : V → (i : I) → A i)
    (cap : I → ℕ)
    (sameBase : ∀ x y, rel x y → base x = base y)
    (support : ∀ x, ∃ s : Finset I, ∀ i, coord x i ≠ base x i → i ∈ s)
    (edge : ∀ x y, rel x y →
      ∃ i, coord x i ≠ coord y i ∧ c x y ≤ cap i) :
    ∃ d : V → ℕ, ∀ x y, rel x y → ¬ (d x = c x y ∧ d y = c x y) := by
  classical
  apply safe_spokes_of_bounded_active_coordinates rel c coord base cap sameBase
    ?_ edge
  intro x
  obtain ⟨s, hs⟩ := support x
  refine ⟨s.sup cap + 1, ?_⟩
  intro i hi
  exact Nat.lt_succ_of_le (Finset.le_sup (f := cap) (hs i hi))

end W868

#print axioms W868.safe_spokes_of_bounded_active_coordinates
#print axioms W868.safe_spokes_of_finite_active_coordinates
