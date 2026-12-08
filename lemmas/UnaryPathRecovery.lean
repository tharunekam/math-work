import UnarySupplierPath

namespace UnarySupplierPath

/-- A number in the binary interval starting at `2 ^ b` has no bit above `b`. -/
private theorem leading_exponent_le {a b u v : Nat}
    (same : 2 ^ a + u = 2 ^ b + v) (small : v < 2 ^ b) : a ≤ b := by
  by_cases ordered : a ≤ b
  · exact ordered
  · have next : b + 1 ≤ a := by omega
    have gap : (2 : Nat) ^ (b + 1) ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide) next
    rw [Nat.pow_succ] at gap
    omega

/-- The total width and the mask of suffix widths recover the whole path. -/
theorem eq_of_width_offsets {xs ys : List Nat} (sameWidth : width xs = width ys)
    (sameOffsets : offsets xs = offsets ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons h hs =>
      change 0 = h + 1 + width hs at sameWidth
      omega
  | cons g gs ih =>
    cases ys with
    | nil =>
      change g + 1 + width gs = 0 at sameWidth
      omega
    | cons h hs =>
      change g + 1 + width gs = h + 1 + width hs at sameWidth
      change 2 ^ width gs + offsets gs = 2 ^ width hs + offsets hs at sameOffsets
      have tailWidth : width gs = width hs := Nat.le_antisymm
        (leading_exponent_le sameOffsets (offsets_lt_scale hs))
        (leading_exponent_le sameOffsets.symm (offsets_lt_scale gs))
      have tailOffsets : offsets gs = offsets hs := by
        rw [tailWidth] at sameOffsets
        exact Nat.add_left_cancel sameOffsets
      have tailEq : gs = hs := ih tailWidth tailOffsets
      have headEq : g = h := by omega
      rw [headEq, tailEq]

/-- A positive start, a final value and the width uniquely determine a unary path. -/
theorem eq_of_width_advance {xs ys : List Nat} {v : Nat} (positive : 0 < v)
    (sameWidth : width xs = width ys) (sameEnd : advance v xs = advance v ys) : xs = ys := by
  apply eq_of_width_offsets sameWidth
  have left := cancel xs v positive
  have right := cancel ys v positive
  rw [sameWidth, sameEnd] at left
  exact Nat.add_left_cancel (left.trans right.symm)


private theorem width_le_of_same_advance {xs ys : List Nat} {v : Nat}
    (start : 2 ≤ v) (sameEnd : advance v xs = advance v ys) :
    width xs ≤ width ys := by
  by_cases ordered : width xs ≤ width ys
  · exact ordered
  · have step : width ys + 1 ≤ width xs := by omega
    have growth : (2 : Nat) ^ (width ys + 1) ≤ 2 ^ width xs :=
      Nat.pow_le_pow_right (by decide) step
    have gap := Nat.mul_le_mul_right (v - 1) growth
    rw [Nat.pow_succ, Nat.mul_assoc] at gap
    have twice : v ≤ 2 * (v - 1) := by omega
    have order := Nat.mul_le_mul_left (2 ^ width ys) twice
    have lower := path_lower xs v (by omega)
    have upper := cancel ys v (by omega)
    omega

/-- From a start of at least two, the endpoint alone recovers every jump.
The strict lower bound for a width separates its endpoints from all lower widths. -/
theorem eq_of_advance {xs ys : List Nat} {v : Nat} (start : 2 ≤ v)
    (sameEnd : advance v xs = advance v ys) : xs = ys := by
  have sameWidth := Nat.le_antisymm (width_le_of_same_advance start sameEnd)
    (width_le_of_same_advance start sameEnd.symm)
  exact eq_of_width_advance (by omega) sameWidth sameEnd

end UnarySupplierPath
