import Rule30DyadicAncestors

/-!
# The first nineteen diagonals at the eastern edge of the Rule 30 singleton

Rule30PrizeKit's `Rule30ColumnSeparation.right_cycle` (revision `b388c9f`)
uses a finite right-edge window. The projection through diagonal eighteen
returns in 256 steps and supplies the physical bits for signed first-arrival
records.
-/

namespace W51.MirrorFirst

open W51.DyadicAncestors W51.Rewind

private def advance (x : ℕ) : ℕ := (x ^^^ ((x <<< 1) ||| (x <<< 2))) % (2^19)

def front : ℕ → ℕ
  | 0 => 1
  | t+1 => advance (front t)

private theorem advance_bit (x j : ℕ) (hj : j < 19) :
    (advance x).testBit j = step x.testBit j := by
  simp only [advance, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases j with _ | _ | i
  · simp [step]
  · simp [step]
  · simp [step, show 1 ≤ i+2 by omega, show 2 ≤ i+2 by omega,
      show i+2-1=i+1 by omega]

theorem accurate (t j : ℕ) (hj : j < 19) : (front t).testBit j = actual t j := by
  induction t generalizing j with
  | zero => interval_cases j <;> decide +kernel
  | succ t ih =>
    have tick : actual (t+1) = step (actual t) := by simpa using actual_add t 1
    rw [tick]
    exact (advance_bit (front t) j hj).trans
      (step_local _ _ j (fun i hi => ih i (by omega)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem return_256 : front 256 = front 0 := by decide +kernel

/-- The nineteen-bit readout from the eastern edge repeats from time zero. -/
theorem front_period (t : ℕ) : front (t+256) = front t := by
  induction t with
  | zero => exact return_256
  | succ t ih =>
    change advance (front (t+256)) = advance (front t)
    exact congrArg advance ih

end W51.MirrorFirst
