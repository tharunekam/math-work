import Mathlib

namespace OMAHarmonic

open Finset

/-- Each complete dyadic block from the starting exponent contributes at least one half. -/
private theorem block_sum_lower (m d : ℕ) :
    (d : ℝ) / 2 ≤ ∑ n ∈ range (2 ^ (m + d)),
      (if 2 ^ m ≤ n then (n : ℝ)⁻¹ else 0) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
  | succ d ih =>
    let b : ℕ := 2 ^ (m + d)
    have hb : 0 < b := by dsimp [b]; positivity
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    have hm : 2 ^ m ≤ b := by
      change 2 ^ m ≤ 2 ^ (m + d)
      rw [pow_add]
      have hpower : 1 ≤ 2 ^ d := Nat.succ_le_of_lt (by positivity : 0 < 2 ^ d)
      simpa using Nat.mul_le_mul_left (2 ^ m) hpower
    have hpow : 2 ^ (m + (d + 1)) = b + b := by
      change 2 ^ ((m + d) + 1) = b + b
      rw [pow_succ]
      change b * 2 = b + b
      omega
    have hsum : (1 : ℝ) / 2 ≤ ∑ i ∈ range b,
        (if 2 ^ m ≤ b + i then ((b + i : ℕ) : ℝ)⁻¹ else 0) := by
      calc
        (1 : ℝ) / 2 = ∑ _i ∈ range b, (2 * (b : ℝ))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hbR] <;> ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < b := Finset.mem_range.mp hi
          rw [if_pos (show 2 ^ m ≤ b + i by omega)]
          simp only [← one_div]
          apply one_div_le_one_div_of_le
          · exact_mod_cast (show 0 < b + i by omega)
          · exact_mod_cast (show b + i ≤ 2 * b by omega)
    rw [hpow, Finset.sum_range_add]
    calc
      ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 := by push_cast; ring
      _ ≤ _ := add_le_add ih hsum

/-- The harmonic sum over the upper half of the dyadic scales has mass at least `j / 4`. -/
theorem window_lower (j : ℕ) :
    (j : ℝ) / 4 ≤ ∑ n ∈ Finset.range (2 ^ j),
      (if 2 ^ (j / 2) ≤ n then (n : ℝ)⁻¹ else 0) := by
  have h := block_sum_lower (j / 2) (j - j / 2)
  rw [show j / 2 + (j - j / 2) = j by omega] at h
  refine le_trans ?_ h
  have hc : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 2 * (j - j / 2) by omega)
  linarith

end OMAHarmonic
