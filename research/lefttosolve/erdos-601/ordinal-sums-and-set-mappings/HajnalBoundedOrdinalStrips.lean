import BoundedOrdinalStrips
import HajnalBoundedFreeSet

/-! Ordinal products with an arbitrary initial left factor κ > μ⁺ and at most μ blocks. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- At every κ > μ⁺, at most μ columns admit a simultaneous independent selection. -/
theorem independent_columns_above_successor (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (big : Order.succ μ < κ) (I : Type) (width : #I ≤ μ)
    (G : SimpleGraph (I × κ.ord.ToType))
    (F : I × κ.ord.ToType → Finset (I × κ.ord.ToType))
    (cover : ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) :
    ∃ f : I → κ.ord.ToType → κ.ord.ToType, (∀ i, Function.Injective (f i)) ∧
      ∀ x y : I × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
  have le : μ ≤ κ := (Order.le_succ μ).trans big.le
  apply independent_columns_of_free_projection κ (infinite.trans le) I (width.trans le) G F cover
  exact hajnal_free_set_bounded μ κ infinite big (by simp) (projectedNeighbors F)
    (mk_projectedNeighbors_le μ infinite width F)

/-- For a well-order of type κ·β, cardinality at most μ in the multiplier suffices
for all infinite μ and all κ greater than μ⁺, including singular κ. -/
theorem at_initial_times_above_successor (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ)
    (big : Order.succ μ < κ) (β : Ordinal.{0}) (width : β.card ≤ μ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (κ.ord * β) :=
  at_initial_times_of_columns κ β
    (independent_columns_above_successor μ κ infinite big β.ToType (by simpa using width))

end OrdinalRay

#print axioms OrdinalRay.independent_columns_above_successor
#print axioms OrdinalRay.at_initial_times_above_successor
