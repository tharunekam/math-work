import Rule30FrozenCorrection

/-!
# The first discrepancy in a translated copy of the singleton trace

Follow the vertical line through the western site at distance 2^h from its
first occupied time onward. For h ≥ 5, its first eighteen bits agree with the
origin trace. The nineteenth bit differs. Only the first nineteen west
diagonals are needed, and their joint word repeats after four steps from
time 20. All finite computations below reduce in the kernel.
-/

namespace W51.FirstDiscrepancy

open W51.FrozenCorrection

private def advance (x : ℕ) : ℕ :=
  ((x <<< 2) ^^^ ((x <<< 1) ||| x)) % (2 ^ 19)

private def front : ℕ → ℕ
  | 0 => 1
  | t + 1 => advance (front t)

private theorem west_zero (t : ℕ) : west 0 t = true := by
  simpa [west] using W51.Rule30Strip.left_edge t

private theorem west_one (t : ℕ) : west 1 (t+1) = true := by
  change Rule30.state (t+1) ((1 : ℤ) - ((t+1 : ℕ) : ℤ)) = true
  rw [show (1 : ℤ) - ((t+1 : ℕ) : ℤ) = -(t : ℤ) by omega,
    Rule30.state_succ, Rule30.step,
    W51.Rule30Strip.left_exterior t (-(t : ℤ)-1) (by omega), W51.Rule30Strip.left_edge t]
  rfl

private theorem west_step (r t : ℕ) : west (r+2) (t+1) =
    xor (west r t) (west (r+1) t || west (r+2) t) := by
  have step := W51.WestClockPivots.singleton_follows (0 : ℤ) 0 t r
  simpa [W51.WestClockPivots.singleton, west, sub_eq_add_neg, add_comm] using step

private theorem accurate (t j : ℕ) (hj : j < 19) :
    (front t).testBit j = west j t := by
  induction t generalizing j with
  | zero => interval_cases j <;> decide +kernel
  | succ t ih =>
    have edge : (front t).testBit 0 = true := (ih 0 (by decide)).trans (west_zero t)
    cases j with
    | zero => simp [front, advance, edge, west_zero]
    | succ j =>
      cases j with
      | zero => simp [front, advance, edge, west_one]
      | succ r =>
        change (advance (front t)).testBit (r+2) = west (r+2) (t+1)
        rw [west_step]
        simp [advance, show r+2 < 19 by omega,
          show 2 ≤ r+2 by omega, show 1 ≤ r+2 by omega,
          show r+2-1=r+1 by omega, ih r (by omega), ih (r+1) (by omega),
          ih (r+2) (by omega)]

private theorem repeats (s : ℕ) : front (20+s+4) = front (20+s) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    change advance (front (20+s+4)) = advance (front (20+s))
    exact congrArg advance ih

private theorem repeat_blocks (t m : ℕ) (ht : 20 ≤ t) : front (t+m*4) = front t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step := repeats (t+m*4-20)
    rw [show 20+(t+m*4-20)=t+m*4 by omega] at step
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]

private theorem at_dyadic (h r : ℕ) (hh : 5 ≤ h) : front (2^h+r) = front (32+r) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos a))
  have time : 2^(5+a)+r = (32+r)+(8*m)*4 := by
    rw [pow_add, hm, Nat.mul_succ]
    norm_num
    <;> omega
  rw [time]
  exact repeat_blocks (32+r) (8*m) (by omega)

private theorem table : ∀ r : Fin 19,
    ((front (32+r.val)).testBit r.val = (front r.val).testBit r.val ↔ r.val < 18) := by
  decide +kernel

/-- Age eighteen is the first disagreement with the singleton center trace
along every western vertical line at dyadic distance at least 32. -/
theorem first_discrepancy (h r : ℕ) (hh : 5 ≤ h) (hr : r < 19) :
    (Rule30.state (2^h+r) (-((2^h : ℕ) : ℤ)) = Rule30.centerColumn r ↔ r < 18) := by
  have lhs : Rule30.state (2^h+r) (-((2^h : ℕ) : ℤ)) = west r (2^h+r) := by
    unfold west
    congr 1 <;> omega
  have rhs : Rule30.centerColumn r = west r r := by
    simp [Rule30.centerColumn, west]
  rw [lhs, rhs, ← accurate (2^h+r) r hr, ← accurate r r hr, at_dyadic h r hh]
  exact table ⟨r,hr⟩

end W51.FirstDiscrepancy
