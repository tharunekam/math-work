import Mathlib

/-!
# A componentwise bound on the cost of repairing mixed squares

In a crossing block of a cube, the endpoints of each conflict edge correspond
to the two crossings of a forbidden mixed square. Conflict edges stay within
their connected component and join opposite parities. Deleting every crossing
on one side of each component therefore repairs all mixed squares in the block.

The side can be chosen separately in each component. The exact saving over
half the total side weight is half the sum of the component weight imbalances.
This works for any component labels and any nonnegative integral costs.
-/

namespace Erdos86.ComponentRepair

open scoped BigOperators

/-- A vertex cover obtained by choosing one bipartition side in each block. -/
def deleteSide {V C : Type*} (block : V → C) (side : V → Bool)
    (choice : C → Bool) (v : V) : Prop :=
  side v = choice (block v)

theorem cover_conflicts {V C : Type*} (conflict : V → V → Prop)
    (block : V → C) (side : V → Bool)
    (same : ∀ x y, conflict x y → block x = block y)
    (opposite : ∀ x y, conflict x y → side x ≠ side y)
    (choice : C → Bool) (x y : V) (edge : conflict x y) :
    deleteSide block side choice x ∨ deleteSide block side choice y := by
  have h := opposite x y edge
  unfold deleteSide
  rw [same x y edge]
  cases hx : side x <;> cases hy : side y <;> cases hc : choice (block y) <;> simp_all

/-- Select the side of smaller cost in a tie-stable way. -/
def cheaper {C : Type*} (left right : C → ℕ) (c : C) : Bool :=
  decide (left c ≤ right c)

theorem local_cost {C : Type*} (left right : C → ℕ) (c : C) :
    (if cheaper left right c then left c else right c) = min (left c) (right c) := by
  by_cases h : left c ≤ right c
  · simp [cheaper, h, min_eq_left h]
  · have h' : right c ≤ left c := by omega
    simp [cheaper, h, min_eq_right h']

/-- The exact saving from choosing the cheaper side independently, retaining
    both the total cost and the local imbalance without rounding. -/
theorem twice_cost_add_imbalance {C : Type*} (blocks : Finset C) (left right : C → ℕ) :
    2 * (∑ c ∈ blocks, if cheaper left right c then left c else right c) +
        (∑ c ∈ blocks, max (left c) (right c) - min (left c) (right c)) =
        ∑ c ∈ blocks, (left c + right c) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [local_cost]
  by_cases h : left c ≤ right c
  · rw [min_eq_left h, max_eq_right h]
    omega
  · have h' : right c ≤ left c := by omega
    rw [min_eq_right h', max_eq_left h']
    omega

end Erdos86.ComponentRepair

#print axioms Erdos86.ComponentRepair.cover_conflicts
#print axioms Erdos86.ComponentRepair.local_cost
#print axioms Erdos86.ComponentRepair.twice_cost_add_imbalance
