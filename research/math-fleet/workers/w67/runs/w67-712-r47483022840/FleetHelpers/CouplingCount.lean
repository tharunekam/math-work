prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.CouplingCount

/-- The complete discrepancy estimate for two coupled, integer-valued scores.
The common nonnegative integer weight can represent any finite rational law
after clearing its denominator. -/
theorem discrepancy (rows : List (Nat × Int × Int × Bool))
    (legal : ∀ z, z ∈ rows → -1 ≤ z.2.1 ∧ z.2.1 ≤ 1 ∧ -1 ≤ z.2.2.1 ∧ z.2.2.1 ≤ 1 ∧
      (z.2.2.2 = false → z.2.1 = z.2.2.1)) :
    (rows.map (fun z => (z.1 : Int)*(z.2.1-z.2.2.1))).sum ≤
      2*(rows.map (fun z => if z.2.2.2 then (z.1 : Int) else 0)).sum := by
  induction rows with
  | nil => decide
  | cons z xs ih =>
    have one := legal z (List.Mem.head xs)
    have tail := ih (fun y hy => legal y (List.Mem.tail z hy))
    simp only [List.map_cons, List.sum_cons]
    cases c : z.2.2.2 with
    | false =>
      rw [one.2.2.2.2 c]
      simp only [Int.sub_self, Int.mul_zero, Bool.false_eq_true, if_false, Int.zero_add]
      exact tail
    | true =>
      have d : z.2.1-z.2.2.1 ≤ 2 := by omega
      have m := Int.mul_le_mul_of_nonneg_left d (show 0 ≤ (z.1 : Int) by omega)
      simp only [if_true, Int.mul_add]
      omega

#print axioms discrepancy
end FleetHelpers.CouplingCount
