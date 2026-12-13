import Mathlib

namespace Erdos552
open scoped BigOperators

/-- The mixed closed-leave moment is nonnegative for entrywise nonnegative
original and closed-leave matrices. -/
theorem pronic_closed_leave_mixed_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j) :
    0 ≤ Matrix.trace (A*(Q*Q*Q)) := by
  classical
  change 0 ≤ ∑ i, (A*((Q*Q)*Q)) i i
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (hA i j)
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg ?_ (hQ k i)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (hQ j l) (hQ l k))

/-- The normalized principal plus bulk plus balanced-pair mixed-cube limit. -/
theorem pronic_closed_leave_mixed_limit (a p : ℝ)
    (ha : 1 < a) (hm : 16*a*(a-1)*p=1) :
    27/8 + (1-2*p) - 2*p*(2*a-1)^3 =
      39/8-a-1/(4*(a-1)) := by
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a-1 ≠ 0 := by linarith
  have hd : 16*a*(a-1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha0) ha1
  have hp : p = 1/(16*a*(a-1)) := by
    apply (eq_div_iff hd).2
    calc
      p*(16*a*(a-1)) = 16*a*(a-1)*p := by ring
      _ = 1 := hm
  rw [hp]
  field_simp
  <;> ring

/-- The mixed moment forces the balanced integral shift to be at most four. -/
theorem pronic_closed_leave_mixed_cap (a : ℝ)
    (ha : 5 ≤ a) :
    39/8-a-1/(4*(a-1)) < 0 := by
  have hpos : 0 < 1/(4*(a-1)) := div_pos (by norm_num) (by linarith)
  linarith

/-- Only the three fixed positive-trace possibilities 3, 5, 7 remain. -/
theorem pronic_closed_leave_remaining_traces (a t : ℤ)
    (ha : 2 ≤ a) (hb : a ≤ 4) (ht : t=2*a-1) :
    t=3 ∨ t=5 ∨ t=7 := by omega

end Erdos552

#print axioms Erdos552.pronic_closed_leave_mixed_cube
#print axioms Erdos552.pronic_closed_leave_mixed_limit
#print axioms Erdos552.pronic_closed_leave_mixed_cap
#print axioms Erdos552.pronic_closed_leave_remaining_traces
