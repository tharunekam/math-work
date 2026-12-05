import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

namespace Erdos132.CapCubeArithmetic

private theorem sum_square (a b : ℕ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by
  rcases le_total a b with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (k^2)]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (k^2)]

/-- A purely integer estimate for the rounded positive root arising from the
planar single-distance second moment. Zero and one are allowed. -/
theorem rounded_square_le_cube (n : ℕ) :
    ((n + Nat.sqrt (n^2 * (8*(n-1)+1))) / 4)^2 ≤ n^3 := by
  let s := Nat.sqrt (n^2 * (8*(n-1)+1))
  let q := (n+s)/4
  change q^2 ≤ n^3
  have four : 4*q ≤ n+s := by
    change 4*((n+s)/4) ≤ n+s
    omega
  have sq : (4*q)^2 ≤ (n+s)^2 := Nat.pow_le_pow_left four 2
  have root : s^2 ≤ n^2 * (8*(n-1)+1) := Nat.sqrt_le' _
  have coarse : 2*n^2 + 2*(n^2 * (8*(n-1)+1)) ≤ 16*n^3 := by
    cases n with
    | zero => decide
    | succ k =>
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]
  nlinarith only [sq,sum_square n s,root,coarse]

end Erdos132.CapCubeArithmetic
#print axioms Erdos132.CapCubeArithmetic.rounded_square_le_cube
