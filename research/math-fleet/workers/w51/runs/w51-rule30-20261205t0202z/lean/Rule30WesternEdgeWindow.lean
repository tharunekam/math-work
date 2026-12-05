import Rule30FrozenCorrection

/-!
# The first nineteen diagonals at the western edge of the Rule 30 singleton

Rule30PrizeKit's `Rule30ColumnSeparation` (revision `b388c9f`) proves
period four for the larger width-20 western window after time 20. Here the
nineteen-bit physical readout and its period are used by the western first
discrepancy theorem and the signed first-arrival classifiers.
-/

namespace W51.FirstDiscrepancy

open W51.FrozenCorrection

private def advance (x : ℕ) : ℕ :=
  ((x <<< 2) ^^^ ((x <<< 1) ||| x)) % (2 ^ 19)

def front : ℕ → ℕ
  | 0 => 1
  | t + 1 => advance (front t)

private theorem advance_bit (x j : ℕ) (hj : j < 19) :
    (advance x).testBit j =
      xor (decide (2 ≤ j) && x.testBit (j-2)) ((decide (1 ≤ j) && x.testBit (j-1)) || x.testBit j) := by
  simp only [advance, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]

theorem accurate (t j : ℕ) (hj : j < 19) :
    (front t).testBit j = west j t := by
  induction t generalizing j with
  | zero => interval_cases j <;> decide +kernel
  | succ t ih =>
    have edge : (front t).testBit 0 = true := (ih 0 (by decide)).trans (west_zero t)
    change (advance (front t)).testBit j = west j (t+1)
    rw [advance_bit _ j hj]
    cases j with
    | zero =>
      change (false ^^ (false || (front t).testBit 0)) = west 0 (t+1)
      rw [edge, west_zero]
      decide
    | succ j =>
      cases j with
      | zero =>
        change (false ^^ ((front t).testBit 0 || (front t).testBit 1)) = west 1 (t+1)
        rw [edge, west_one]
        cases (front t).testBit 1 <;> decide
      | succ r =>
        rw [show decide (2 ≤ r+2) = true from decide_eq_true (by omega),
          show decide (1 ≤ r+2) = true from decide_eq_true (by omega)]
        change ((front t).testBit r ^^ ((front t).testBit (r+1) || (front t).testBit (r+2))) =
          west (r+2) (t+1)
        rw [west_step, ih r (by omega), ih (r+1) (by omega), ih (r+2) (by omega)]

private theorem repeats (s : ℕ) : front (20+s+4) = front (20+s) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    change advance (front (20+s+4)) = advance (front (20+s))
    exact congrArg advance ih

theorem repeat_blocks (t m : ℕ) (ht : 20 ≤ t) : front (t+m*4) = front t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step := repeats (t+m*4-20)
    rw [show 20+(t+m*4-20)=t+m*4 by omega] at step
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]

end W51.FirstDiscrepancy
