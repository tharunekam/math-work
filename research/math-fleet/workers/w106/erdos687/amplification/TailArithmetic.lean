import Lean.Elab.Tactic.Omega

namespace W106.DiagonalTail

/-- Integer form of (1+1/(2L))^h ≤ 1+h/L for h≤L.
No division, analytic functions or nonzero hypothesis are needed. -/
theorem row_weight (L h : Nat) (hh : h ≤ L) :
    L * (2*L+1)^h ≤ (L+h)*(2*L)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hstep : (L+h)*(2*L+1) ≤ (L+(h+1))*(2*L) := by
      calc
        _ = (L+h)*(2*L) + (L+h) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (L+h)*(2*L) + 2*L := Nat.add_le_add_left (by omega) _
        _ = _ := by
          rw [show L+(h+1) = (L+h)+1 by omega, Nat.add_mul, Nat.one_mul]
    calc
      _ = (L*(2*L+1)^h)*(2*L+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ ((L+h)*(2*L)^h)*(2*L+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ((L+h)*(2*L+1))*(2*L)^h := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((L+(h+1))*(2*L))*(2*L)^h := Nat.mul_le_mul_right _ hstep
      _ = _ := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

#print axioms row_weight

end W106.DiagonalTail
