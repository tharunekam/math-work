prelude
import Init.Classical

/-! Assemble independent order copies across columns whose sizes and order types may differ. -/

namespace OrdinalRay

universe u v

/-- Each column can use its own map and its own order type. If the order on
different columns is exactly the order of their indices, the union of independent
column copies with no crossing edge is an independent copy of the entire order. -/
theorem assemble_independent_column_copies {X : Type u} {I : Type v}
    (column : X → I) (before : I → I → Prop) (r edge : X → X → Prop)
    (between : ∀ x y, column x ≠ column y → (r x y ↔ before (column x) (column y)))
    (row : I → X → X)
    (stays : ∀ i x, column x = i → column (row i x) = i)
    (oneToOne : ∀ i x y, column x = i → column y = i → row i x = row i y → x = y)
    (order : ∀ i x y, column x = i → column y = i → (r (row i x) (row i y) ↔ r x y))
    (inside : ∀ i x y, column x = i → column y = i → x ≠ y → ¬ edge (row i x) (row i y))
    (across : ∀ x y, column x ≠ column y → ¬ edge (row (column x) x) (row (column y) y)) :
    ∃ f : X → X, (∀ x y, f x = f y → x = y) ∧ (∀ x y, r (f x) (f y) ↔ r x y) ∧
      (∀ x y, x ≠ y → ¬ edge (f x) (f y)) ∧ ∀ x, column (f x) = column x := by
  let f (x : X) := row (column x) x
  have fixed (x : X) : column (f x) = column x := stays _ x rfl
  refine ⟨f, ?_, ?_, ?_, fixed⟩
  · intro x y eq
    have same : column x = column y := (fixed x).symm.trans ((congrArg column eq).trans (fixed y))
    have changeRow : row (column x) x = f y := eq
    rw [same] at changeRow
    exact oneToOne (column y) x y same rfl changeRow
  · intro x y
    cases Classical.em (column x = column y) with
    | inl same =>
      change r (row (column x) x) (row (column y) y) ↔ r x y
      rw [same]
      exact order (column y) x y same rfl
    | inr same =>
      have diff : column (f x) ≠ column (f y) :=
        fun eq => same ((fixed x).symm.trans (eq.trans (fixed y)))
      exact (between (f x) (f y) diff).trans (by rw [fixed x, fixed y]; exact (between x y same).symm)
  · intro x y ne
    cases Classical.em (column x = column y) with
    | inl same =>
      change ¬ edge (row (column x) x) (row (column y) y)
      rw [same]
      exact inside (column y) x y same rfl ne
    | inr same => exact across x y same

end OrdinalRay

#print axioms OrdinalRay.assemble_independent_column_copies
