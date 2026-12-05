import Mathlib

namespace OMA.A093811Tail
open Finset

private theorem geometricBandBound (K first last : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc first last, 2 * 9^d * band d ≤ 13 * 5^d * 9^K) :
    ((∑ d ∈ Icc first last, band d : ℕ) : ℚ) ≤
      ((13 / 2 : ℚ) * 9^K) * ((5 / 9 : ℚ)^first / (1 - 5/9)) := by
  have scale : 0 ≤ (13 / 2 : ℚ) * 9^K := by positivity
  have each (d : ℕ) (hd : d ∈ Icc first last) :
      (band d : ℚ) ≤ ((13 / 2 : ℚ) * 9^K) * (5/9)^d := by
    have hb : (2 : ℚ) * 9^d * (band d : ℚ) ≤ 13 * 5^d * 9^K := by
      exact_mod_cast hband d hd
    have pos : (0 : ℚ) < 2 * 9^d := by positivity
    calc
      (band d : ℚ) ≤ (13 * 5^d * 9^K) / (2 * 9^d) :=
        (le_div_iff₀ pos).2 (by simpa only [mul_comm (band d : ℚ)] using hb)
      _ = ((13 / 2 : ℚ) * 9^K) * (5/9)^d := by
        rw [div_pow]
        field_simp
  have finiteGeom :
      ∑ d ∈ Icc first last, (5 / 9 : ℚ)^d ≤ (5 / 9 : ℚ)^first / (1 - 5/9) := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  rw [Nat.cast_sum]
  calc
    ∑ d ∈ Icc first last, (band d : ℚ) ≤
        ∑ d ∈ Icc first last, ((13 / 2 : ℚ) * 9^K) * (5/9)^d := sum_le_sum each
    _ = ((13 / 2 : ℚ) * 9^K) * ∑ d ∈ Icc first last, (5 / 9 : ℚ)^d :=
        (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left finiteGeom scale

theorem geometricAggregation (K R : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc 9 (K - 5), 2 * 9^d * band d ≤ 13 * 5^d * 9^K)
    (hR : 1000 * R ≤ 9^K) :
    1000 * ((∑ d ∈ Icc 9 (K - 5), band d) + R) < 81 * 9^K := by
  have hs := geometricBandBound K 9 (K - 5) band hband
  have hr : 1000 * (R : ℚ) ≤ (9 : ℚ)^K := by exact_mod_cast hR
  have pos : (0 : ℚ) < 9^K := by positivity
  norm_num at hs
  have result : 1000 * (((∑ d ∈ Icc 9 (K - 5), band d : ℕ) : ℚ) + R) < 81 * (9 : ℚ)^K := by
    rw [Nat.cast_sum]
    linarith only [hs, hr, pos]
  exact_mod_cast result

theorem geometricFromTwo (L : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc 2 (L - 5), 2 * 9^d * band d ≤ 13 * 5^d * 9^L) :
    ∑ d ∈ Icc 2 (L - 5), band d ≤ 5 * 9^L := by
  have hs := geometricBandBound L 2 (L - 5) band hband
  have pos : (0 : ℚ) < 9^L := by positivity
  norm_num at hs
  have result : ((∑ d ∈ Icc 2 (L - 5), band d : ℕ) : ℚ) ≤ 5 * (9 : ℚ)^L := by
    rw [Nat.cast_sum]
    linarith only [hs, pos]
  exact_mod_cast result

end OMA.A093811Tail
