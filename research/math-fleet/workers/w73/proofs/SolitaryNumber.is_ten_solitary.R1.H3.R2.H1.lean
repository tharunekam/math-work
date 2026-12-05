import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R2

-- Credit: @tharunekam

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2.H1 := by
  intro n hn hbound
  have positive : 225 * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hn)
  have exclude (p : ℕ) (hp : (9 : ℚ) / 5 < Nat.abundancyIndex (225 * p)) : ¬ p ∣ n := by
    intro hd
    exact (not_lt_of_ge hbound)
      (hp.trans_le (Nat.abundancyIndex_le_of_dvd positive (Nat.mul_dvd_mul_left 225 hd)))
  change Nat.Coprime ((3 * 5) * 13) n
  apply Nat.Coprime.mul_left
  · apply Nat.Coprime.mul_left
    · exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (exclude 3 (by decide))
    · exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (exclude 5 (by decide))
  · exact (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (exclude 13 (by decide))
