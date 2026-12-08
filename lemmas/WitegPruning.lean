import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Global abundance comparisons used for the upper and lower leaves of
witeg4's even-base H3 search. The target removes the seven fixed ordinary
prime factors from the unitary-perfect ratio 2. -/
namespace WitegPruning

def factor (t : ℕ) : ℚ := ((t : ℚ)+1)/t

def fixed : ℚ := factor 3 * factor 5 * factor 7 * factor 19 * factor 31 * factor 223 * factor 607

def target : ℚ := 4196191/4194304

theorem target_times_fixed : target * fixed = 2 := by norm_num [target,fixed,factor]

theorem factor_gt_one {t : ℕ} (ht : 0 < t) : 1 < factor t := by
  have rt : (0:ℚ) < t := by exact_mod_cast ht
  exact (lt_div_iff₀ rt).2 (by linarith)

theorem factor_antitone {a b : ℕ} (pos : 0 < a) (h : a ≤ b) : factor b ≤ factor a := by
  have pa : (0:ℚ) < a := by exact_mod_cast pos
  have hab : (a:ℚ) ≤ b := by exact_mod_cast h
  exact (div_le_div_iff₀ (pa.trans_le hab) pa).2 (by nlinarith)

def repeated (a w f z g : ℕ) : ℚ := factor (2^a) * factor (w^f) * factor (z^g)

/-- The exact repeated-prime contribution is always strictly larger than one. -/
theorem repeated_gt_one {a w f z g : ℕ} (wp : 0 < w) (zp : 0 < z) :
    1 < repeated a w f z g := by
  have h₂ := factor_gt_one (Nat.pow_pos (n:=a) (by decide : 0 < 2))
  have hw := factor_gt_one (Nat.pow_pos (n:=f) wp)
  have hz := factor_gt_one (Nat.pow_pos (n:=g) zp)
  unfold repeated
  exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h₂ hw.le) hz.le

/-- Lower exponent and base bounds give the program's exact upper multiplier. -/
theorem repeated_le {a f g w z Z : ℕ} (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g)
    (wp : 0 < w) (zp : 0 < Z) (hz : Z ≤ z) :
    repeated a w f z g ≤ repeated 128 w 32 Z 2 := by
  have hbin := factor_antitone (a:=2^128) (b:=2^a) (by positivity)
    (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have hw := factor_antitone (Nat.pow_pos (n:=32) wp) (Nat.pow_le_pow_right wp hf)
  have hzm : Z^2 ≤ z^g := (Nat.pow_le_pow_left hz 2).trans (Nat.pow_le_pow_right (zp.trans_le hz) hg)
  have hzz := factor_antitone (Nat.pow_pos (n:=2) zp) hzm
  have fw := (factor_gt_one (Nat.pow_pos (n:=f) wp)).le
  have fz := (factor_gt_one (Nat.pow_pos (n:=g) (zp.trans_le hz))).le
  have b0 := (factor_gt_one (Nat.pow_pos (n:=128) (by decide : 0<2))).le
  unfold repeated
  exact mul_le_mul (mul_le_mul hbin hw (by linarith) (by linarith)) hzz (by linarith)
    (mul_nonneg (by linarith) (by linarith [factor_gt_one (Nat.pow_pos (n:=32) wp)]))

/-- A genuine search state is strictly below TARGET and its upper estimate
is at least TARGET. Either Python pruning comparison therefore rules it out. -/
theorem state_interval {ratio rest cap base actual : ℚ}
    (ratio_pos : 0 < ratio) (rest_ge : 1 ≤ rest) (actual_gt : 1 < actual)
    (rest_bound : rest ≤ cap) (actual_bound : actual ≤ base)
    (perfect : fixed * (ratio * actual * rest) = 2) :
    ratio < target ∧ target ≤ ratio * base * cap := by
  have known : 0 < fixed := by norm_num [fixed, factor]
  have eq : ratio * actual * rest = target :=
    (mul_left_cancel₀ known.ne') (perfect.trans (by rw [mul_comm, target_times_fixed]))
  constructor
  · rw [← eq]
    calc
      ratio < ratio * actual := lt_mul_of_one_lt_right ratio_pos actual_gt
      _ ≤ ratio * actual * rest := le_mul_of_one_le_right (mul_nonneg ratio_pos.le (by linarith)) rest_ge
  · rw [← eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left actual_bound ratio_pos.le) rest_bound (by linarith)
      (mul_nonneg ratio_pos.le (by linarith))

end WitegPruning
