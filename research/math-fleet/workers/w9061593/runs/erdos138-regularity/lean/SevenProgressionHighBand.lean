import SevenProgressionNormGap

open scoped goldenRatio

namespace A154258.SevenProgression

/-- Retained exponent relative to the top of the empty band. -/
def highIndex (m e : ℕ) : Option ℕ := if m ≤ e then some (e-m) else none

noncomputable def highPower (m e : ℕ) : ℝ := if m ≤ e then φ^e else 0

noncomputable def lowPower (m e : ℕ) : ℝ := if m ≤ e then 0 else φ^e

theorem high_power_factor (m e : ℕ) :
    φ^m * optionalPower φ (highIndex m e) = highPower m e := by
  by_cases h : m ≤ e
  · simp only [highIndex, if_pos h, optionalPower, highPower]
    rw [← pow_add]
    congr 1
    omega
  · simp [highIndex, highPower, h, optionalPower]

noncomputable def originalHigh (m s t : ℕ) : ℝ :=
  Real.sqrt 5 * highPower m s + highPower m (2*t)

noncomputable def originalLow (m s t : ℕ) : ℝ :=
  Real.sqrt 5 * lowPower m s + lowPower m (2*t)

theorem original_high_factor (m s t : ℕ) :
    φ^m * center φ (highIndex m s) (highIndex m (2*t)) = originalHigh m s t := by
  have coeff : 2 * φ - 1 = Real.sqrt 5 := by unfold Real.goldenRatio; ring
  unfold center originalHigh
  rw [coeff, mul_add, mul_left_comm (φ^m) (Real.sqrt 5), high_power_factor, high_power_factor]

theorem binet_original_band_split (m s t : ℕ) :
    5 * ((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) =
      originalHigh m s t + originalLow m s t + binetError s t := by
  have merge (e : ℕ) : highPower m e + lowPower m e = φ^e := by
    by_cases h : m ≤ e <;> simp [highPower, lowPower, h]
  rw [binet_original_shift]
  unfold originalHigh originalLow
  linear_combination -(Real.sqrt 5) * merge s - merge (2*t)

theorem low_power_bound (m k e : ℕ) (separated : e ≤ k ∨ m ≤ e) :
    0 ≤ lowPower m e ∧ lowPower m e ≤ φ^k := by
  by_cases hi : m ≤ e
  · simp only [lowPower, if_pos hi]
    exact ⟨le_rfl, (pow_pos Real.goldenRatio_pos k).le⟩
  · rw [lowPower, if_neg hi]
    exact ⟨(pow_pos Real.goldenRatio_pos _).le,
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le (separated.resolve_right hi)⟩

theorem original_low_bound (m k s t : ℕ) (ordinary : s ≤ k ∨ m ≤ s)
    (squared : 2*t ≤ k ∨ m ≤ 2*t) :
    0 ≤ originalLow m s t ∧ originalLow m s t ≤ 4 * φ^k := by
  obtain ⟨as,bs⟩ := low_power_bound m k s ordinary
  obtain ⟨at_,bt⟩ := low_power_bound m k (2*t) squared
  have root : Real.sqrt 5 ≤ 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), sq_nonneg (Real.sqrt 5 - 3)]
  have bound := mul_le_mul root bs as (by norm_num : (0:ℝ) ≤ 3)
  unfold originalLow
  exact ⟨add_nonneg (mul_nonneg (Real.sqrt_nonneg _) as) at_, by linarith only [bound,bt]⟩

private theorem ratio_lower : (8:ℝ)/5 < φ := by
  have root : (11:ℝ)/5 < Real.sqrt 5 := by
    by_contra! bad
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg 5) bad 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at sq
    norm_num at sq
  change (8:ℝ)/5 < (1 + Real.sqrt 5)/2
  linarith only [root]

/-- A 16-exponent empty band and a displacement measured at least 36 exponents lower
leave less than one eighth of the least possible nonzero high scale. -/
theorem empty_band_numeric_gap {n k m : ℕ} (width : m=k+16) (above : n+36 ≤ m) :
    9 * φ^k + 71 * φ^n < φ^m / 8 := by
  have small16 : (162:ℝ) ≤ φ^16 :=
    (by norm_num : (162:ℝ) ≤ ((8:ℝ)/5)^16).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/5) ratio_lower.le 16)
  have small36 : (1278:ℝ) ≤ φ^36 :=
    (by norm_num : (1278:ℝ) ≤ ((8:ℝ)/5)^36).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/5) ratio_lower.le 36)
  have low : 162 * φ^k ≤ φ^m := by
    rw [width,pow_add]
    have h := mul_le_mul_of_nonneg_left small16 (pow_pos Real.goldenRatio_pos k).le
    linarith only [h]
  have high : 1278 * φ^n ≤ φ^m := by
    have h := mul_le_mul_of_nonneg_left small36 (pow_pos Real.goldenRatio_pos n).le
    have mono := pow_le_pow_right₀ Real.one_lt_goldenRatio.le above
    rw [pow_add] at mono
    linarith only [h, mono]
  linarith only [low,high,pow_pos Real.goldenRatio_pos m]

/-- Two *original* eligible shifts at distance ≤6d have equal genuine high parts. The
four band hypotheses allow both singleton and completely discarded terms. -/
theorem original_high_equal_on_band {n k m s t u v : ℕ} {d : ℝ}
    (width : m=k+16) (above : n+36 ≤ m) (step : d < φ^(n+1))
    (sBand : s ≤ k ∨ m ≤ s) (tBand : 2*t ≤ k ∨ m ≤ 2*t)
    (uBand : u ≤ k ∨ m ≤ u) (vBand : 2*v ≤ k ∨ m ≤ 2*v)
    (observed : |((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) -
      ((Nat.fib u : ℝ) + (Nat.fib v : ℝ)^2)| ≤ 6*d) :
    originalHigh m s t = originalHigh m u v := by
  have gap := scaled_high_row_gap m (highIndex m s) (highIndex m (2*t))
    (highIndex m u) (highIndex m (2*v))
  rw [original_high_factor,original_high_factor] at gap
  rcases gap with eq | far
  · exact eq
  exfalso
  let x := ((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) - ((Nat.fib u : ℝ) + (Nat.fib v : ℝ)^2)
  let low := originalLow m s t - originalLow m u v
  let err := binetError s t - binetError u v
  have decompose : originalHigh m s t - originalHigh m u v = 5*x - (low+err) := by
    dsimp [x,low,err]
    linarith only [binet_original_band_split m s t, binet_original_band_split m u v]
  have lowBound : |low| ≤ 9*φ^k := by
    obtain ⟨l1,u1⟩ := original_low_bound m k s t sBand tBand
    obtain ⟨l2,u2⟩ := original_low_bound m k u v uBand vBand
    apply abs_le.mpr
    dsimp [low]
    constructor <;> linarith only [l1,l2,u1,u2,pow_pos Real.goldenRatio_pos k]
  have errBound : |err| ≤ 11 := abs_binet_difference s t u v
  have originalBound : 5*|x| ≤ 30*d := by change |x| ≤ 6*d at observed; linarith only [observed]
  have normalized : 30*d + 11 ≤ 71*φ^n := by
    have h := mul_le_mul_of_nonneg_left Real.goldenRatio_lt_two.le (pow_pos Real.goldenRatio_pos n).le
    have one : (1:ℝ) ≤ φ^n := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) Real.one_lt_goldenRatio.le n
    rw [pow_succ] at step
    linarith only [h,one,step]
  have errorSum := abs_add_le low err
  have distance := abs_sub (5*x) (low+err)
  rw [← decompose, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5)] at distance
  linarith only [far,distance,errorSum,originalBound,lowBound,errBound,normalized,
    empty_band_numeric_gap width above]

end A154258.SevenProgression
