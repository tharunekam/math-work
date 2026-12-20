prelude
import FinitelyEnumeratedColoring
import IndependentOrderCopy

/-! An independent full copy in any graph given a finite orientation and a point partition property. -/

namespace OrdinalRay

universe u

/-- Every undirected edge is in at least one endpoint's finite list. The graph
can have uncountably many vertices and no common degree bound is required. -/
theorem full_copy_of_finite_lists {V : Type u} (r edge : V → V → Prop)
    (wf : WellFounded r) (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (out : V → List V) (cover : ∀ x y, edge x y → y ∈ out x ∨ x ∈ out y)
    (full : HasConstantOrderCopy (Nat × List Nat) r) :
    Exists (fun f : V → V => (∀ a b, f a = f b → a = b) ∧
      (∀ a b, r (f a) (f b) ↔ r a b) ∧ ∀ a b, a ≠ b → ¬ edge (f a) (f b)) := by
  cases color_finitely_enumerated_map r wf trich minimum out with
  | intro color proper =>
    apply independent_copy_of_point_partition r edge full color
    intro x y ne adj equ
    cases cover x y adj with
    | inl hit => exact proper x y ne hit equ
    | inr hit => exact proper y x ne.symm hit equ.symm

end OrdinalRay

#print axioms OrdinalRay.full_copy_of_finite_lists
