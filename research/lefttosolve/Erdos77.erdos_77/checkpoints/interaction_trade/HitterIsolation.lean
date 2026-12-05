import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace Erdos77HitterIsolation

/-- A positive integer penalty outside a prescribed minimal feasible set isolates it
if the penalty at any outside element exceeds the total cost of the set. -/
theorem unique_min_of_penalty {α : Type*} (H : Finset α) (feasible : Finset α → Prop)
    (hmin : ∀ T, feasible T → T ⊆ H → H = T)
    (cost : α → ℕ) (onH : ∀ x ∈ H, cost x = 1)
    (offH : ∀ x, x ∉ H → H.card < cost x) (T : Finset α)
    (feasT : feasible T) (hne : H ≠ T) :
    H.sum cost < T.sum cost := by
  classical
  have outside : ¬ T ⊆ H := fun h => hne (hmin T feasT h)
  obtain ⟨x, hx, hxH⟩ := Finset.not_subset.mp outside
  have hsum : H.sum cost = H.card := by
    calc
      H.sum cost = H.sum (fun _ => 1) := Finset.sum_congr rfl onH
      _ = H.card := by simp
  rw [hsum]
  exact (offH x hxH).trans_le (Finset.single_le_sum (fun y _ => Nat.zero_le (cost y)) hx)

#print axioms unique_min_of_penalty

end Erdos77HitterIsolation
