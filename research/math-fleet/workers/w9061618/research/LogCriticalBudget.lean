import CriticalSidonHeight

/-! A logarithmic height penalty in the critical Sidon construction. -/

namespace DenseSidon.MixedRadix.LogCritical

open Critical (rate rate_bounds loss_transfer)

def width (k : ℕ) : ℕ := (k+1).log2+1

theorem width_small (k : ℕ) : width k ≤ k+1 := by
  have h : (k+1).log2 < k+1 := (Nat.log2_lt (Nat.succ_ne_zero k)).mpr Nat.lt_two_pow_self
  unfold width
  omega

theorem width_cap (k : ℕ) : k+1 ≤ 2^(width k) := Nat.lt_log2_self.le

theorem width_step (k : ℕ) : width (k+1) ≤ width k+1 := by
  have cap : k+1 < 2^((k+1).log2+1) := Nat.lt_log2_self
  have grow := Nat.mul_lt_mul_of_pos_right cap (by decide : 0<2)
  have rhs : (2:ℕ)^((k+1).log2+2) = 2^((k+1).log2+1)*2 := Nat.pow_succ _ _
  have step : k+1+1 < 2^((k+1).log2+2) := by rw [rhs]; omega
  have logstep : (k+1+1).log2 < (k+1).log2+2 :=
    (Nat.log2_lt (Nat.succ_ne_zero (k+1))).mpr step
  change (k+1+1).log2+1 ≤ ((k+1).log2+1)+1
  omega

theorem width_gap {i j : ℕ} (h : i≤j) : width j ≤ width i+(j-i) := by
  have rise (d : ℕ) : width (i+d) ≤ width i+d := by
    induction d with
    | zero => simp
    | succ d ih =>
      change width ((i+d)+1) ≤ (width i+d)+1
      exact Nat.le_trans (width_step (i+d)) (Nat.succ_le_succ ih)
  simpa only [Nat.add_sub_of_le h] using rise (j-i)

noncomputable def labels (k : ℕ) : ℕ := ⌊rate*(k:ℝ)^2-8*(width k:ℝ)⌋₊
noncomputable def deletions (k : ℕ) : ℕ := ⌊rate*(k:ℝ)^2-24*(width k:ℝ)⌋₊

theorem cap_nonneg {k : ℕ} (hk : 32 ≤ k) : 0 ≤ rate*(k:ℝ)^2 - 8*(width k:ℝ) := by
  have h : (32:ℝ) ≤ k := by exact_mod_cast hk
  have z : (0:ℝ) ≤ k := by positivity
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  nlinarith only [w,mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ)),
    mul_nonneg (show 0 ≤ (k:ℝ)-32 by linarith) z,h]

/-- Every pair of active heights satisfies an integer exponent estimate with a
logarithmic gap, including all floor errors. -/
theorem collision_exponent {k s : ℕ} (hk : 32 ≤ k) (hs : 32 ≤ s)
    (overlap : s*s ≤ labels k + labels s) :
    2*(labels k + labels s) ≤ k*k + deletions k := by
  have a : (labels k:ℝ) ≤ rate*(k:ℝ)^2-8*(width k:ℝ) := Nat.floor_le (cap_nonneg hk)
  have b : (labels s:ℝ) ≤ rate*(s:ℝ)^2-8*(width s:ℝ) := Nat.floor_le (cap_nonneg hs)
  have cr : (s:ℝ)^2 ≤ (labels k:ℝ) + labels s := by
    rw [pow_two]
    exact_mod_cast overlap
  have transfer := loss_transfer a b cr
  have nz : 0 ≤ rate := by linarith [rate_bounds.1]
  have nonneg : (0:ℝ) ≤ 8*(width k:ℝ)+8*(width s:ℝ) := by positivity
  have cost : 24*(width k:ℝ) ≤ (3+rate)*(8*(width k:ℝ)+8*(width s:ℝ)) := by
    nlinarith only [mul_nonneg nz nonneg,show (0:ℝ) ≤ width s by positivity]
  have f : rate*(k:ℝ)^2-24*(width k:ℝ) < (deletions k:ℝ)+1 := Nat.lt_floor_add_one _
  have bound : 2*((labels k:ℝ)+(labels s:ℝ)) < (k:ℝ)*(k:ℝ)+(deletions k:ℝ)+1 := by
    nlinarith only [transfer,cost,f]
  have exact_bound : 2*(labels k+labels s)<k*k+deletions k+1 := by exact_mod_cast bound
  omega

/-- The actual finite list of signed collision witnesses obeys the critical
deletion cap. This uses the same list as the mixed-radix construction. -/
theorem list_size {q r A B k s : ℕ} (xs : List ℕ) (nxs : xs.length ≤ B)
    (hk : 32 ≤ k) (hs : 32 ≤ s) (overlap : 2^(s*s)<q) (hit : q ≤ A*B)
    (combined : 2^(k*k) ≤ q*r) (high : A ≤ 2^(labels k)) (low : B ≤ 2^(labels s)) :
    (collisionList q r (A*B/q) (A/r) xs).length ≤ 2^(2+deletions k) := by
  have cap := overlap.trans_le (hit.trans (Nat.mul_le_mul high low))
  rw [←Nat.pow_add] at cap
  have heights : s*s ≤ labels k+labels s := by
    by_contra! h
    have flip := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt h)
    omega
  have ex := collision_exponent hk hs heights
  let count := (collisionList q r (A*B/q) (A/r) xs).length
  have start := Nat.mul_le_mul_left count combined
  have vol := collisionList_volume q r A B xs nxs
  have top := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul high high) (Nat.mul_le_mul low low))
  have form : 4*((2^(labels k)*2^(labels k))*(2^(labels s)*2^(labels s))) =
      2^(2+((labels k+labels k)+(labels s+labels s))) := by simp only [Nat.pow_add]
  have last := Nat.pow_le_pow_right (by decide : 0<2) (show
    2+((labels k+labels k)+(labels s+labels s)) ≤ (2+deletions k)+k*k by omega)
  rw [←form,Nat.pow_add] at last
  exact Nat.le_of_mul_le_mul_right (start.trans (vol.trans (top.trans last))) (Nat.pow_pos (by decide : 0<2))

/-- At every height at least 64, the label exponent exceeds the deletion exponent
by sixteen times the binary length of k+1. -/
theorem label_deletion_gap {k : ℕ} (hk : 64 ≤ k) :
    labels k = deletions k + 16*width k := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have z : (0:ℝ) ≤ k := by positivity
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have nonneg : 0 ≤ rate*(k:ℝ)^2-24*(width k:ℝ) := by
    nlinarith only [w,mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ)),
      mul_nonneg (show 0 ≤ (k:ℝ)-64 by linarith) z,h]
  unfold labels deletions
  have split : rate*(k:ℝ)^2-8*(width k:ℝ) = (rate*(k:ℝ)^2-24*(width k:ℝ))+((16*width k:ℕ):ℝ) := by push_cast; ring
  rw [split,Nat.floor_add_natCast nonneg (16*width k)]

/-- The complete two-height summation still leaves thirteen binary lengths of exponent
units of prime supply before the logarithmic prime-count denominator. -/
theorem total_height_room {k : ℕ} (hk : 64 ≤ k) :
    (k+1)*(k+1)*2^(2+deletions k) ≤ 2^(labels k-13*width k) := by
  have gap := label_deletion_gap hk
  have large : 1 ≤ (k+1).log2 := (Nat.le_log2 (Nat.succ_ne_zero k)).mpr (by omega)
  have w2 : 2 ≤ width k := by unfold width; omega
  have growth := width_cap k
  have t := Nat.mul_le_mul growth growth
  rw [←Nat.pow_add] at t
  have raised := Nat.mul_le_mul_right (2^(2+deletions k)) t
  rw [←Nat.pow_add] at raised
  exact raised.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

end DenseSidon.MixedRadix.LogCritical

#print axioms DenseSidon.MixedRadix.LogCritical.collision_exponent
#print axioms DenseSidon.MixedRadix.LogCritical.list_size
#print axioms DenseSidon.MixedRadix.LogCritical.total_height_room
