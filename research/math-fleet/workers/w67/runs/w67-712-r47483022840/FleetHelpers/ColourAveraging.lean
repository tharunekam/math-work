import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Finite double counting for a family produced by a random colouring. -/

namespace FleetHelpers.ColourAveraging

open Finset

/-- If each construction outcome accepts at most cap objects, and each object has at most
a D/B fraction of bad outcomes, the edge bound holds after clearing denominators. -/
theorem packing_bound {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq Y]
    (T : Finset Y) (bad : X → Y → Prop) [∀ x y, Decidable (bad x y)] (B D cap : ℕ)
    (rows : ∀ x, (T.filter fun y => ¬ bad x y).card ≤ cap)
    (columns : ∀ y ∈ T, B*(univ.filter (fun x => bad x y)).card ≤ D*Fintype.card X) :
    B*T.card ≤ B*cap + D*T.card := by
  let N := Fintype.card X
  let good := fun y => (univ.filter fun x => ¬ bad x y).card
  have col (y : Y) (hy : y ∈ T) : B*N ≤ B*good y + D*N := by
    have part : (univ.filter (fun x => bad x y)).card + good y = N := by
      simpa only [good,N,card_univ] using
        ((univ : Finset X).card_filter_add_card_filter_not (fun x => bad x y))
    calc
      _ = B*((univ.filter fun x => bad x y).card + good y) := by rw [part]
      _ = B*good y + B*(univ.filter fun x => bad x y).card := by rw [Nat.mul_add,Nat.add_comm]
      _ ≤ _ := Nat.add_le_add_left (columns y hy) _
  have total : ∑ y ∈ T, good y ≤ N*cap := calc
    _ = ∑ x : X, (T.filter fun y => ¬ bad x y).card := by
      simp only [good,card_filter]
      exact sum_comm
    _ ≤ ∑ _x : X, cap := sum_le_sum fun x _ => rows x
    _ = _ := by simp [N]
  have combined : (B*T.card)*N ≤ (B*cap+D*T.card)*N := calc
    _ = ∑ _y ∈ T, B*N := by simp [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
    _ ≤ ∑ y ∈ T, (B*good y + D*N) := sum_le_sum col
    _ = B*(∑ y ∈ T, good y) + (D*T.card)*N := by
      rw [sum_add_distrib,← mul_sum]
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ B*(N*cap) + (D*T.card)*N := Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right combined Fintype.card_pos

end FleetHelpers.ColourAveraging
