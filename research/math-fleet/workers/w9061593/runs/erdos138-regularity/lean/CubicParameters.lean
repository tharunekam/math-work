import Good

namespace E138Regularity.Cubic

open E138Regularity

/-- A common cube tolerance for both parameter values with order three. -/
noncomputable def delta : ℝ := 1 / (2:ℝ)^25

/-- The explicit cost from the prime-cyclic inverse theorem of order three. -/
noncomputable def inverseCost : ℝ := (2:ℝ)^220 * Real.log (3/delta)^12

theorem orders {k : ℕ} (hk : k=4 ∨ k=5) : order k = 3 := by
  rcases hk with rfl|rfl <;> decide

theorem delta_bounds {k : ℕ} (hk : k=4 ∨ k=5) :
    0 < delta ∧ delta ≤ tolerance k ∧ tolerance k ≤ 1 := by
  rcases hk with rfl|rfl <;> norm_num [delta,tolerance]

theorem log_bound : 0 < Real.log (3/delta) ∧ Real.log (3/delta) ≤ 32 := by
  have base : (1:ℝ) < 3/delta := by norm_num [delta]
  refine ⟨Real.log_pos base, ?_⟩
  have cmp : 3/delta ≤ (2:ℝ)^27 := by norm_num [delta]
  have h := Real.log_le_log (lt_trans zero_lt_one base) cmp
  rw [Real.log_pow] at h
  have l2 : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
  push_cast at h
  linarith

theorem inverseCost_bounds : 0 < inverseCost ∧ inverseCost ≤ (2:ℝ)^280 := by
  have h := log_bound
  constructor
  · exact mul_pos (by positivity) (pow_pos h.1 _)
  · calc
      inverseCost ≤ (2:ℝ)^220 * 32^12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2 _) (by positivity)
      _ = (2:ℝ)^280 := by
        rw [show (32:ℝ)=2^5 by norm_num, ← pow_mul, ← pow_add]

/-- The quantitative lower bounds on the length and correlation survive
replacing the explicit inverse cost by one uniform power of two. -/
theorem inverse_output {p L corr : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (length : Real.exp (Real.log p / inverseCost) ≤ L)
    (bias : p*L*Real.exp (-inverseCost) ≤ corr) :
    p^((1:ℝ)/(2:ℝ)^280) ≤ L ∧ p*L*Real.exp (-((2:ℝ)^280)) ≤ corr := by
  obtain ⟨cp,cb⟩ := inverseCost_bounds
  have pp := lt_of_lt_of_le zero_lt_one hp
  constructor
  · rw [Real.rpow_def_of_pos pp]
    apply le_trans _ length
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hp) cp cb
  · apply le_trans _ bias
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg pp.le hL)
    exact Real.exp_le_exp.mpr (neg_le_neg cb)

end E138Regularity.Cubic
