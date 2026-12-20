import FiniteRightPartitions
import TwoSidedRectangle

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Finite maps in both directions admit a full-cardinality empty rectangle. -/
theorem rectangle_between_uncountable_finite_maps {X Y : Type}
    (right : X → Finset Y) (left : Y → Finset X) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y :=
  two_sided_rectangle_of_one_sided (fun nbr => one_sided_rectangle_between_uncountable_sets nbr)
    right left hx hy

end OrdinalRay

#print axioms OrdinalRay.rectangle_between_uncountable_finite_maps
