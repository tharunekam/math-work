module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Recover an exact logarithm cell from a pair of integer power comparisons.
The exponents may be large: the proof never evaluates the powers. -/

public section

namespace Erdos1052.Prime41LogEnclosures

theorem log_cell_of_powers {a b s k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlo : b ^ s * 2 ^ k < a ^ s) (hhi : a ^ s < b ^ s * 2 ^ (k + 1)) :
    (k : ℝ) < (s : ℝ) * (Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2) ∧
    (s : ℝ) * (Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2) < (k : ℝ) + 1 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hl : (b : ℝ) ^ s * 2 ^ k < (a : ℝ) ^ s := by exact_mod_cast hlo
  have hu : (a : ℝ) ^ s < (b : ℝ) ^ s * 2 ^ (k + 1) := by exact_mod_cast hhi
  have low := Real.log_lt_log (mul_pos (pow_pos hb' _) (pow_pos htwo _)) hl
  have high := Real.log_lt_log (pow_pos ha' _) hu
  rw [Real.log_mul (pow_pos hb' _).ne' (pow_pos htwo _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at low
  rw [Real.log_mul (pow_pos hb' _).ne' (pow_pos htwo _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at high
  have log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_div ha'.ne' hb'.ne', ← mul_div_assoc]
  constructor
  · apply (lt_div_iff₀ log_two_pos).2
    linarith only [low]
  · apply (div_lt_iff₀ log_two_pos).2
    linarith only [high]

end Erdos1052.Prime41LogEnclosures
