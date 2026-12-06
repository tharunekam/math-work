import DyadicWheel

/-! A real-valued subexponential upper bound for the canonical covering length. -/

namespace Fleet687.DyadicWheel

/-- A uniform real-valued form of the wheel bound, with explicit constants. -/
theorem log_Y_add_one_le (x : ℕ) (hx : 2 ≤ x) :
    Real.log ((Erdos687.Y x : ℝ) + 1) ≤ 128 * (x : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨z, small, window⟩ := Y_subexponential_all_cutoffs x hx
  have one : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have xp : 0 < (x : ℝ) := zero_lt_one.trans_le one
  let t := (x : ℝ) ^ (4 / 5 : ℝ)
  have tone : 1 ≤ t := Real.one_le_rpow one (by norm_num)
  have five : t ^ 5 = (x : ℝ) ^ 4 := by
    calc
      _ = t ^ (5 : ℝ) := (Real.rpow_natCast t 5).symm
      _ = (x : ℝ) ^ ((4 / 5 : ℝ) * 5) := (Real.rpow_mul xp.le _ _).symm
      _ = (x : ℝ) ^ (4 : ℝ) := by norm_num
      _ = _ := Real.rpow_natCast _ 4
  have zsmall : (z : ℝ) ≤ 16 * t := by
    by_contra! larger
    have strict : (16 * t) ^ 5 < (z : ℝ) ^ 5 := by gcongr
    have bound : (z : ℝ) ^ 5 < 2 ^ 20 * (x : ℝ) ^ 4 := by exact_mod_cast small
    rw [mul_pow, five] at strict
    norm_num at strict bound
    linarith
  have logx : Real.log (x : ℝ) ≤ 5 / 4 * t := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le tone)
    rw [show Real.log t = (4 / 5 : ℝ) * Real.log (x : ℝ) from Real.log_rpow xp _] at h
    linarith
  have y : (Erdos687.Y x : ℝ) + 1 ≤ (64 * (x : ℝ) + 1) * (4 : ℝ) ^ z := by
    exact_mod_cast Nat.succ_le_of_lt window
  have size : 64 * (x : ℝ) + 1 ≤ 65 * (x : ℝ) := by linarith
  have four := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have sixty := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 65)
  calc
    _ ≤ Real.log ((65 * (x : ℝ)) * (4 : ℝ) ^ z) :=
      Real.log_le_log (by positivity) (y.trans (mul_le_mul_of_nonneg_right size (by positivity)))
    _ = Real.log 65 + Real.log (x : ℝ) + (z : ℝ) * Real.log 4 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) xp.ne',
        Real.log_pow]
    _ ≤ _ := by
      have loss := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg z)
      linarith

/-- In particular the canonical covering length plus one has an explicit
subexponential majorant independent of the prime factor pattern of x. -/
theorem Y_add_one_le_exp (x : ℕ) (hx : 2 ≤ x) :
    (Erdos687.Y x : ℝ) + 1 ≤ Real.exp (128 * (x : ℝ) ^ (4 / 5 : ℝ)) := by
  simpa only [Real.exp_log (show 0 < (Erdos687.Y x : ℝ) + 1 by positivity)] using
    Real.exp_le_exp.mpr (log_Y_add_one_le x hx)

end Fleet687.DyadicWheel

#print axioms Fleet687.DyadicWheel.log_Y_add_one_le
#print axioms Fleet687.DyadicWheel.Y_add_one_le_exp
