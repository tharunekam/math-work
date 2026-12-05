import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R2

/-! An upper bound on the abundancy index excludes three divisors of a multiple of 225. -/

-- Credit: @tharunekam

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2.H1 := by
  intro n hn hbound
  have positive : 225 * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hn)
  have exclude (p : ℕ) (hp : (9 : ℚ) / 5 < Nat.abundancyIndex (225 * p)) : ¬ p ∣ n := by
    intro hd
    exact (not_lt_of_ge hbound)
      (hp.trans_le (Nat.abundancyIndex_le_of_dvd positive (Nat.mul_dvd_mul_left 225 hd)))
  have above (a b sa sb : ℕ) (hc : a.Coprime b) (ha : σ 1 a = sa) (hb : σ 1 b = sb)
      (h : (9 : ℚ) / 5 < ((sa * sb : ℕ) : ℚ) / ((a * b : ℕ) : ℚ)) :
      (9 : ℚ) / 5 < Nat.abundancyIndex (a * b) := by
    rw [Nat.abundancyIndex, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, ha, hb]
    exact h
  change Nat.Coprime ((3 * 5) * 13) n
  apply Nat.Coprime.mul_left
  · apply Nat.Coprime.mul_left
    · apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
      exact exclude 3 (above 27 25 40 31 (by decide) (by decide) (by decide) (by norm_num))
    · apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      exact exclude 5 (above 9 125 13 156 (by decide) (by decide) (by decide) (by norm_num))
  · apply (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr
    exact exclude 13 (above 225 13 403 14 (by decide) (by decide) (by decide) (by norm_num))
