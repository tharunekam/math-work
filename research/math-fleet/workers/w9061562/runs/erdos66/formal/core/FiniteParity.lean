import Init.Data.Int.Pow
import Init.Data.List.Int.Sum

namespace Erdos66.FiniteParity

/-- Evaluate the generating polynomial of a finite list, retaining multiplicity. -/
def weight (x : Int) (s : List Nat) : Int := (s.map fun a => x ^ a).sum

/-- One sum for each ordered pair. -/
def orderedSums (s t : List Nat) : List Nat := s.flatMap fun a => t.map (a + ·)

private theorem weight_append (x : Int) (s t : List Nat) :
    weight x (s ++ t) = weight x s + weight x t := by
  unfold weight
  rw [List.map_append, List.sum_append_int]

private theorem weight_shift (x : Int) (a : Nat) (s : List Nat) :
    weight x (s.map (a + ·)) = x ^ a * weight x s := by
  induction s with
  | nil => simp [weight]
  | cons b t ih =>
    change x ^ (a + b) + weight x (t.map (a + ·)) = x ^ a * (x ^ b + weight x t)
    rw [Int.pow_add, ih, Int.mul_add]

theorem orderedSums_weight (x : Int) (s t : List Nat) :
    weight x (orderedSums s t) = weight x s * weight x t := by
  induction s with
  | nil => simp [weight, orderedSums]
  | cons a s ih =>
    change weight x (t.map (a + ·) ++ orderedSums s t) = (x ^ a + weight x s) * weight x t
    rw [weight_append, weight_shift, ih, Int.add_mul]

/-- The signed sum over all ordered pair sums equals the square of the carrier's signed count. -/
theorem finite_parity_square (s : List Nat) :
    weight (-1) (orderedSums s s) = weight (-1) s ^ 2 := by
  rw [orderedSums_weight, Int.pow_succ, Int.pow_one]

theorem finite_parity_nonnegative (s : List Nat) :
    0 ≤ weight (-1) (orderedSums s s) := by
  rw [finite_parity_square]
  exact Int.sq_nonneg _

end Erdos66.FiniteParity

#print axioms Erdos66.FiniteParity.orderedSums_weight
#print axioms Erdos66.FiniteParity.finite_parity_square
#print axioms Erdos66.FiniteParity.finite_parity_nonnegative
