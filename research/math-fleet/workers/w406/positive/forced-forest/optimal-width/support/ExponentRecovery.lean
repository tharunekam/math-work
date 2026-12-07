import Init

namespace MathFleet.W406.ExponentRecovery

/-- The exponent is characterized by the adjacent powers of two. -/
theorem log2_of_bounds (a n : Nat) (lo : 2^a ≤ n) (hi : n < 2^(a+1)) :
    n.log2 = a := by
  induction a generalizing n with
  | zero =>
    have one : n = 1 := by simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at lo hi; omega
    subst n
    rfl
  | succ a ih =>
    have pos : 0 < 2^a := Nat.pow_pos (by decide)
    have lower : 2^a ≤ n/2 := by
      rw [Nat.pow_succ] at lo
      omega
    have upper : n/2 < 2^(a+1) := by
      rw [Nat.pow_succ] at hi
      omega
    have big : 2 ≤ n := by
      rw [Nat.pow_succ] at lo
      omega
    rw [Nat.log2_def, if_pos big, ih (n/2) lower upper]

/-- The registered window reconstructs the dyadic scale from the recurrence product. -/
theorem from_window {a total : Nat} (lower : 15*total ≤ 16*2^a)
    (upper : 32*2^a ≤ 33*total) :
    (33*total/32).log2 = a := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  have lo : 2^a ≤ 33*total/32 := by omega
  have hi : 33*total/32 < 2*2^a := by omega
  apply log2_of_bounds a _ lo
  simpa only [Nat.pow_succ, Nat.mul_comm] using hi

#print axioms log2_of_bounds
#print axioms from_window
end MathFleet.W406.ExponentRecovery
