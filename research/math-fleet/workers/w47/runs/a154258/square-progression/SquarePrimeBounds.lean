module
prelude
public import SquarePrimeMask
import Init.ByCases
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem bounds_of_table {P B p : Nat}
    (zero : P.testBit 0 = false) (one : P.testBit 1 = false)
    (cap : P < 2^(B+1)) (mark : P.testBit p = true) : 2 ≤ p ∧ p ≤ B := by
  have nz : p ≠ 0 := by rintro rfl; rw [zero] at mark; contradiction
  have no : p ≠ 1 := by rintro rfl; rw [one] at mark; contradiction
  constructor
  · cases p with
    | zero => exact (nz rfl).elim
    | succ p =>
      cases p with
      | zero => exact (no rfl).elim
      | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))
  · apply Nat.le_of_not_gt
    intro high
    have exp : 2^(B+1) ≤ 2^p := Nat.pow_le_pow_right (by decide) high
    have f : P.testBit p = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le cap exp)
    rw [mark] at f
    contradiction

theorem marks_small {p : Nat} (h : primes.testBit p = true) : 2 ≤ p ∧ p ≤ 16381 :=
  bounds_of_table (by decide +kernel) (by decide +kernel) (by decide +kernel) h

end A154258.SquareProgression
#print axioms A154258.SquareProgression.marks_small
