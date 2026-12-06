import W390PackingDecay
import W390SharpParameters
import W390CubicSauer
import Mathlib.Tactic

namespace W390SharpParameters

/-- The explicit sample size makes every cubic row count satisfy the strict
half-probability bound. -/
theorem real_half_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {m : ℕ}
    (hm : m ≤ columnCount ρ ^ 3) :
    (m : ℝ) ^ 2 * (1 - ρ) ^ columnCount ρ < (1 / 2 : ℝ) := by
  let q := columnCount ρ
  let L := logarithm ρ
  have hL : 4 ≤ L := logarithm_ge_four ρ
  have hm2nat : m ^ 2 ≤ q ^ 6 := by
    calc
      m ^ 2 ≤ (q ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hm 2
      _ = q ^ 6 := by rw [← pow_mul]
  have hm2 : (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 6 := by exact_mod_cast hm2nat
  have hq6nat : q ^ 6 ≤ 2 ^ (9 * L) :=
    W390PackingDecay.sixth_power_le hL (blockWidth_le_pow ρ)
  have hq6 : (q : ℝ) ^ 6 ≤ (2 : ℝ) ^ (9 * L) := by exact_mod_cast hq6nat
  have hdec : (1 - ρ) ^ q ≤ (1 / 2 : ℝ) ^ (16 * L) := column_decay hρ hρ1
  have hscaled :
      (m : ℝ) ^ 2 * (1 - ρ) ^ q ≤ (1 / 2 : ℝ) ^ (7 * L) := by
    calc
      (m : ℝ) ^ 2 * (1 - ρ) ^ q ≤
          (q : ℝ) ^ 6 * (1 - ρ) ^ q :=
        mul_le_mul_of_nonneg_right hm2 (pow_nonneg (sub_nonneg.mpr hρ1) q)
      _ ≤ (2 : ℝ) ^ (9 * L) * (1 / 2 : ℝ) ^ (16 * L) :=
        mul_le_mul hq6 hdec (pow_nonneg (sub_nonneg.mpr hρ1) q)
          (pow_nonneg (by norm_num) _)
      _ = (1 / 2 : ℝ) ^ (7 * L) := by
        rw [show 16 * L = 9 * L + 7 * L by omega, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
  have htail : (1 / 2 : ℝ) ^ (7 * L - 2) ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (7 * L - 2)
  have hsmall : (1 / 2 : ℝ) ^ (7 * L) < 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ (7 * L) = (1 / 2 : ℝ) ^ (2 + (7 * L - 2)) := by
        congr 1
        omega
      _ = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (7 * L - 2) := pow_add _ _ _
      _ ≤ (1 / 2 : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left htail (sq_nonneg _)
      _ < 1 / 2 := by norm_num
  exact hscaled.trans_lt hsmall

/-- Cubic Sauer thresholds and half-density parameters, all independent of the
host size, with an explicit logarithmic column count. -/
theorem uniform_half_parameters {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ m q : ℕ, q = columnCount ρ ∧ m = W390CubicSauer.rowCount q ∧
      0 < m ∧ 4 < q ∧ (∑ i ∈ Finset.range 4, q.choose i) < m ∧ m ≤ q ^ 3 ∧
      ∀ n d : ℕ, 0 < n → d ≤ n → ρ * (n : ℝ) ≤ (d : ℝ) →
        2 * (m ^ 2 * (n - d) ^ q) < n ^ q := by
  let q := columnCount ρ
  let m := W390CubicSauer.rowCount q
  have hq : 64 ≤ q := columnCount_ge hρ
  have hm : m ≤ q ^ 3 := W390CubicSauer.rowCount_le_cube q (by omega)
  have hdec : (m : ℝ) ^ 2 * (1 - ρ) ^ q < (1 / 2 : ℝ) :=
    real_half_bound hρ hρ1 hm
  refine ⟨m, q, rfl, rfl, W390CubicSauer.rowCount_pos q, by omega,
    W390CubicSauer.sum_lt_rowCount q, hm, ?_⟩
  intro n d hn hd hdist
  have hdiff : ((n - d : ℕ) : ℝ) ≤ (1 - ρ) * (n : ℝ) := by
    rw [Nat.cast_sub hd]
    linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ ((n - d : ℕ) : ℝ) by positivity) hdiff q
  have hhalf : (2 : ℝ) * ((m : ℝ) ^ 2 * (1 - ρ) ^ q) < 1 := by linarith
  have hreal : (2 : ℝ) * ((m : ℝ) ^ 2 * ((n - d : ℕ) : ℝ) ^ q) < (n : ℝ) ^ q := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * ((1 - ρ) * (n : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (by norm_num)
      _ = (2 * ((m : ℝ) ^ 2 * (1 - ρ) ^ q)) * (n : ℝ) ^ q := by rw [mul_pow]; ring
      _ < _ := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hhalf
          (show (0 : ℝ) < (n : ℝ) ^ q by positivity)
  exact_mod_cast hreal

end W390SharpParameters
