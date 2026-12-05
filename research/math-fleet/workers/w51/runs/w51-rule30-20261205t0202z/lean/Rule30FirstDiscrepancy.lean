import Rule30FrozenCorrection

/-!
# The first discrepancy in a translated copy of the singleton trace

Follow the vertical line through the western site at distance 2^h from its
first occupied time onward. For h ≥ 5, its first eighteen bits agree with the
origin trace. The nineteenth bit differs. Only the first nineteen west
diagonals are needed, and their joint word repeats after four steps from
time 20. All finite computations below reduce in the kernel.

Rule30PrizeKit's `Rule30ColumnSeparation` at revision `b388c9f` proves the
period-four return for the larger width-20 western window and uses it to
separate mirror columns. The calculation below compares western first-arrival
records with the initial center record, identifying the first mismatch itself.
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
    ring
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
    congr 1
    omega
  have rhs : Rule30.centerColumn r = west r r := by
    simp [Rule30.centerColumn, west]
  rw [lhs, rhs, ← accurate (2^h+r) r hr, ← accurate r r hr, at_dyadic h r hh]
  exact table ⟨r,hr⟩

/-- The first differing age depends only on the western offset modulo four. -/
def mismatchAge (d : ℕ) : ℕ :=
  if d % 2 = 1 then 3 else if d % 4 = 2 then 8 else 18

private theorem mismatch_bound (d : ℕ) : mismatchAge d < 19 := by
  unfold mismatchAge
  split <;> first | decide | split <;> decide

private theorem small_displacements : ∀ d : Fin 24, 0 < d.val → ∀ r : Fin 19,
    r.val ≤ mismatchAge d.val →
    ((front (d.val+r.val)).testBit r.val = (front r.val).testBit r.val ↔
      r.val < mismatchAge d.val) := by
  decide +kernel

/-- For every western site, exactly the ages preceding `mismatchAge d` agree
with the origin before the first difference. This includes the first occupied
time at the western site as age zero. -/
theorem western_first_discrepancy (d r : ℕ) (hd : 0 < d) (hr : r ≤ mismatchAge d) :
    (Rule30.state (d+r) (-(d : ℤ)) = Rule30.centerColumn r ↔ r < mismatchAge d) := by
  have hwidth : r < 19 := lt_of_le_of_lt hr (mismatch_bound d)
  have lhs : Rule30.state (d+r) (-(d : ℤ)) = west r (d+r) := by
    unfold west
    congr 1
    omega
  have rhs : Rule30.centerColumn r = west r r := by simp [Rule30.centerColumn, west]
  rw [lhs, rhs, ← accurate (d+r) r hwidth, ← accurate r r hwidth]
  by_cases small : d < 24
  · exact small_displacements ⟨d,small⟩ hd ⟨r,hwidth⟩ hr
  · let e := 20+d%4
    have he : 0 < e := by dsimp [e]; omega
    have he' : e < 24 := by dsimp [e]; omega
    have htwo : d%2 = e%2 := by dsimp [e]; omega
    have hfour : d%4 = e%4 := by dsimp [e]; omega
    have cut : mismatchAge d = mismatchAge e := by
      unfold mismatchAge
      rw [htwo, hfour]
    have time : d+r = (e+r)+((d-20)/4)*4 := by dsimp [e]; omega
    have ht : 20 ≤ e+r := by dsimp [e]; omega
    rw [time, repeat_blocks (e+r) ((d-20)/4) ht, cut]
    exact small_displacements ⟨e,he'⟩ he ⟨r,hwidth⟩ (cut ▸ hr)

theorem every_western_trace_differs (d : ℕ) (hd : 0 < d) :
    ∃ r < 19, Rule30.state (d+r) (-(d : ℤ)) ≠ Rule30.centerColumn r := by
  refine ⟨mismatchAge d, mismatch_bound d, ?_⟩
  exact fun h => (Nat.lt_irrefl _) ((western_first_discrepancy d _ hd (le_refl _)).mp h)

end W51.FirstDiscrepancy
