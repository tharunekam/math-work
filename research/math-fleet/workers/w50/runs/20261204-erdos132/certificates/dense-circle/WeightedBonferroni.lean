import Init

namespace Erdos132.RadialCollisionBudget

/-- Pair products of different entries, with each unordered pair taken once. -/
def overlaps : List Nat → Nat
  | [] => 0
  | x :: xs => x * xs.sum + overlaps xs

/-- Weighted Bonferroni over a common positive denominator. This also holds for zero. -/
theorem weighted_one (q : Nat) (xs : List Nat) (cap : ∀ x ∈ xs, x ≤ q) :
    q * xs.sum ≤ q*q + overlaps xs := by
  induction xs with
  | nil => simp [overlaps]
  | cons x xs ih =>
    have hx : x ≤ q := cap x (by simp)
    have tail : ∀ y ∈ xs, y ≤ q := fun y hy => cap y (by simp [hy])
    have old := ih tail
    simp only [List.sum_cons, overlaps, Nat.mul_add]
    by_cases h : q ≤ xs.sum
    · have inc : q*x ≤ x*xs.sum := by
        rw [Nat.mul_comm x xs.sum]
        exact Nat.mul_le_mul_right x h
      omega
    · have small : xs.sum ≤ q := by omega
      let e := q-xs.sum
      have split : q = xs.sum+e := by dsimp [e]; omega
      have eqX : q*x = xs.sum*x + e*x := by
        calc
          q*x = (xs.sum+e)*x := congrArg (fun t : Nat => t*x) split
          _ = _ := Nat.add_mul _ _ _
      have eqQ : q*q = q*xs.sum + e*q := by
        calc
          q*q = (xs.sum+e)*q := congrArg (fun t : Nat => t*q) split
          _ = xs.sum*q+e*q := Nat.add_mul _ _ _
          _ = _ := by rw [Nat.mul_comm xs.sum q]
      have inc : e*x ≤ e*q := Nat.mul_le_mul_left e hx
      rw [Nat.mul_comm x xs.sum]
      omega

/-- Each row consists of the normalized incidence numerators at one realized label.
This is the exact form used after clearing the finitely many denominators 2hᵢ. -/
theorem weighted_table (q : Nat) (rows : List (List Nat))
    (cap : ∀ row ∈ rows, ∀ x ∈ row, x ≤ q) :
    q * (rows.map List.sum).sum ≤ rows.length*(q*q)+(rows.map overlaps).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have capRow : ∀ x ∈ row, x ≤ q := cap row (by simp)
    have capRest : ∀ s ∈ rows, ∀ x ∈ s, x ≤ q :=
      fun s hs => cap s (by simp [hs])
    have left := weighted_one q row capRow
    have right := ih capRest
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

#print axioms Erdos132.RadialCollisionBudget.weighted_one
#print axioms Erdos132.RadialCollisionBudget.weighted_table
end Erdos132.RadialCollisionBudget
