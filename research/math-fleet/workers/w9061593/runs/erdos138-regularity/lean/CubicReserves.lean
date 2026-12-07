import TowerBudget

/-! Numeric reserves for truncating and freezing the cubic inverse windows. -/

namespace E138Regularity.Cubic

open OMA.E138Regularity

private theorem small_dyadic (n : ℕ) (h : 8 ≤ n) : 256 ≤ (2:ℕ)^n :=
  (by decide : 256 ≤ (2:ℕ)^8).trans (Nat.pow_le_pow_right Nat.zero_lt_two h)

private theorem cast_dyadic (n : ℕ) : ((2^n : ℕ):ℝ) = (2:ℝ)^n := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem pow_mono_at {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h

private theorem loss_large {k : ℕ} (hk : 4 ≤ k) :
    6 + 2 * 2^280 ≤ lossExponent k := by
  have base := small_dyadic 280 (by decide)
  have h : 6 + 2 * (2:ℕ)^280 ≤ 2^282 := by
    rw [show (282:ℕ) = 280+2 by decide, pow_add]
    omega
  have inner : 282 ≤ 3 * 2^(k+7) := calc
    282 ≤ 3*2^11 := by decide
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact h.trans (pow_mono_at inner)

private theorem exp_cost_bound :
    Real.exp ((2:ℝ)^280) ≤ (4:ℝ)^((2:ℕ)^280) := by
  let n : ℕ := 2^280
  have powcast : (n:ℝ) = (2:ℝ)^280 := cast_dyadic 280
  rw [← powcast, ← mul_one (n:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_three.le.trans (by norm_num)) _

/-- Even the smaller admissible tower pays the correlation loss of the
explicit prime-cyclic inverse after the numerical factors used by truncation. -/
theorem gain_pays_cubic_bias {k : ℕ} (hk : 4 ≤ k) :
    64 * stepGain k ≤ Real.exp (-((2:ℝ)^280)) := by
  have powbd : (2:ℝ)^(6+2*2^280) ≤ (2:ℝ)^(lossExponent k) :=
    pow_le_pow_right₀ (by norm_num) (loss_large hk)
  have cost : 64 * Real.exp ((2:ℝ)^280) ≤ (2:ℝ)^(lossExponent k) := calc
    _ ≤ 64 * (4:ℝ)^((2:ℕ)^280) :=
      mul_le_mul_of_nonneg_left exp_cost_bound (by norm_num)
    _ = (2:ℝ)^(6+2*2^280) := by
      rw [pow_add, pow_mul, show (2:ℝ)^6 = 64 by norm_num, show (2:ℝ)^2 = 4 by norm_num]
    _ ≤ _ := powbd
  rw [stepGain, Real.exp_neg, ← one_div, ← one_div]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
  simpa only [one_mul] using cost

/-- The power of host length surviving Dirichlet straightening, truncation
and degree-two freezing is greater than the scheduled increment exponent. -/
theorem gain_le_cubic_length_exponent {k : ℕ} (hk : 4 ≤ k) :
    stepGain k ≤ 1/(2:ℝ)^346 := by
  have small : 346 ≤ 6 + 2*(2:ℕ)^280 := by
    have base := small_dyadic 280 (by decide)
    omega
  rw [stepGain, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (small.trans (loss_large hk)))

end E138Regularity.Cubic
