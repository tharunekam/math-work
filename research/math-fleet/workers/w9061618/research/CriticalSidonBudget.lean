import AlterationCount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Integer collision bounds for the critical exponent in Cilleruelo's Sidon construction. -/

namespace DenseSidon.MixedRadix.Critical

noncomputable def rate : ℝ := Real.sqrt 2 - 1
noncomputable def labels (k : ℕ) : ℕ := ⌊rate * (k:ℝ)^2 - 8*(k:ℝ)⌋₊
noncomputable def deletions (k : ℕ) : ℕ := ⌊rate * (k:ℝ)^2 - 24*(k:ℝ)⌋₊

private theorem rate_equation : rate^2 + 2*rate = 1 := by
  unfold rate
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem rate_lower : (2:ℝ)/5 < rate := by
  have root := Real.sqrt_nonneg (2:ℝ)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold rate
  by_contra! h
  nlinarith only [sq, mul_nonneg (show 0 ≤ 7/5-Real.sqrt 2 by linarith)
    (show 0 ≤ 7/5+Real.sqrt 2 by linarith)]

/-- The collision and its two label caps turn additive losses D and E in the
binary exponents into the larger loss (3+c)(D+E), with c=√2−1. -/
theorem loss_transfer {X Y u v D E : ℝ}
    (high : u ≤ rate*X-D) (low : v ≤ rate*Y-E) (overlap : Y ≤ u+v) :
    2*(u+v)-X ≤ rate*X-(3+rate)*(D+E) := by
  have rc : 0 ≤ rate := by linarith [rate_lower]
  have t : (1-rate)*(u+v) ≤ rate*X-(D+E) := by
    nlinarith only [high,low,mul_le_mul_of_nonneg_left overlap rc]
  have a : (3+rate)*(1-rate)=2 := by nlinarith only [rate_equation]
  have b : (3+rate)*rate=1+rate := by nlinarith only [rate_equation]
  have m := mul_le_mul_of_nonneg_left t (show 0 ≤ 3+rate by linarith)
  rw [←mul_assoc,a,mul_sub,←mul_assoc,b] at m
  linarith only [m]

private theorem cap_nonneg {k : ℕ} (hk : 32 ≤ k) : 0 ≤ rate*(k:ℝ)^2 - 8*k := by
  have h : (32:ℝ) ≤ k := by exact_mod_cast hk
  have z : (0:ℝ) ≤ k := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_lower]) (sq_nonneg (k:ℝ)),
    mul_nonneg (show 0 ≤ (k:ℝ)-32 by linarith) z,z]

/-- Every pair of active heights satisfies an integer exponent estimate with a
linear gap, including all floor errors. -/
theorem collision_exponent {k s : ℕ} (hk : 32 ≤ k) (hs : 32 ≤ s)
    (overlap : s*s ≤ labels k + labels s) :
    2*(labels k + labels s) ≤ k*k + deletions k := by
  have a : (labels k:ℝ) ≤ rate*(k:ℝ)^2-8*k := Nat.floor_le (cap_nonneg hk)
  have b : (labels s:ℝ) ≤ rate*(s:ℝ)^2-8*s := Nat.floor_le (cap_nonneg hs)
  have cr : (s:ℝ)^2 ≤ (labels k:ℝ) + labels s := by
    rw [pow_two]
    exact_mod_cast overlap
  have transfer := loss_transfer a b cr
  have nz : 0 ≤ rate := by linarith [rate_lower]
  have nonneg : (0:ℝ) ≤ 8*(k:ℝ)+8*s := by positivity
  have cost : 24*(k:ℝ) ≤ (3+rate)*(8*k+8*s) := by
    nlinarith only [mul_nonneg nz nonneg,show (0:ℝ) ≤ s by positivity]
  have f : rate*(k:ℝ)^2-24*k < (deletions k:ℝ)+1 := Nat.lt_floor_add_one _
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
by exactly 16k. This gives an exponential surplus at the critical parameter. -/
theorem label_deletion_gap {k : ℕ} (hk : 64 ≤ k) :
    labels k = deletions k + 16*k := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have z : (0:ℝ) ≤ k := by positivity
  have nonneg : 0 ≤ rate*(k:ℝ)^2-24*k := by
    nlinarith only [mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_lower]) (sq_nonneg (k:ℝ)),
      mul_nonneg (show 0 ≤ (k:ℝ)-64 by linarith) z,z]
  unfold labels deletions
  have split : rate*(k:ℝ)^2-8*k = (rate*(k:ℝ)^2-24*k)+((16*k:ℕ):ℝ) := by push_cast; ring
  rw [split,Nat.floor_add_natCast nonneg (16*k)]

/-- The complete two-height summation still leaves at least 13k binary exponent
units of prime supply before the logarithmic prime-count denominator. -/
theorem total_height_room {k : ℕ} (hk : 64 ≤ k) :
    (k+1)*(k+1)*2^(2+deletions k) ≤ 2^(labels k-13*k) := by
  have gap := label_deletion_gap hk
  have growth : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have t := Nat.mul_le_mul growth growth
  rw [←Nat.pow_add] at t
  have raised := Nat.mul_le_mul_right (2^(2+deletions k)) t
  rw [←Nat.pow_add] at raised
  exact raised.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

end DenseSidon.MixedRadix.Critical

#print axioms DenseSidon.MixedRadix.Critical.collision_exponent
#print axioms DenseSidon.MixedRadix.Critical.list_size
#print axioms DenseSidon.MixedRadix.Critical.label_deletion_gap

#print axioms DenseSidon.MixedRadix.Critical.total_height_room
