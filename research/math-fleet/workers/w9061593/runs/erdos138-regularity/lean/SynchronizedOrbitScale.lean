import FrequencyPairMargin

namespace E138Regularity.Higher
open E138Regularity E138Regularity.Cubic OMA.E138Regularity

/-- The common-domain binary floor itself can serve as the parameter
in the quantitative Bohr progression theorem, even after all k axes. -/
theorem synchronized_orbit_size_budget (k m p : ℕ) (hk : 1 ≤ k) (hm : m ≤ k)
    (large : 2^(2^(3*2^(k+7))) ≤ p) :
    let b := freimanDensityExponent (2^(2*k+8)) m
    (2:ℝ)^220*Real.log (3/frequencyReciprocal b)^12 ≤ Real.log (p:ℝ) := by
  intro b
  have positive : 0 < frequencyReciprocal b := by dsimp [frequencyReciprocal]; positivity
  have one : frequencyReciprocal b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have lp : 0 ≤ Real.log (3/frequencyReciprocal b) := Real.log_nonneg
    ((le_div_iff₀ positive).mpr (by linarith only [one]))
  have num : 3/frequencyReciprocal b ≤ (2:ℝ)^(b+2) := by
    unfold frequencyReciprocal
    rw [div_inv_eq_mul,pow_add]
    nlinarith only [pow_pos (by norm_num : (0:ℝ)<2) b]
  have logCap : Real.log (3/frequencyReciprocal b) ≤ (2:ℝ)^(13*k+24) := by
    have cmp := Real.log_le_log (div_pos (by norm_num) positive) num
    rw [Real.log_pow] at cmp
    have cb : ((b+2:ℕ):ℝ)*Real.log 2 ≤ ((b+2:ℕ):ℝ) := by
      apply mul_le_of_le_one_right (by positivity)
      linarith [Real.log_two_lt_d9]
    refine cmp.trans (cb.trans ?_)
    have bound := freiman_exponent_bound k m hm
    have enough : b+2 ≤ (2:ℕ)^(13*k+24) := by
      rw [show 13*k+24=(13*k+22)+2 by omega,pow_add]
      change freimanDensityExponent (2^(2*k+8)) m+2 ≤ 2^(13*k+22)*4
      have pos := Nat.one_le_pow (13*k+22) 2 (by decide)
      omega
    exact_mod_cast enough
  have cost : (2:ℝ)^220*Real.log (3/frequencyReciprocal b)^12 ≤ (2:ℝ)^(156*k+508) := calc
    _ ≤ (2:ℝ)^220*((2:ℝ)^(13*k+24))^12 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp logCap _) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  have expLe : 156*k+509 ≤ 3*2^(k+7) := by
    rw [pow_add,show (2:ℕ)^7=128 by decide]
    have kcap : k+1 ≤ 2^k := Nat.lt_two_pow_self
    omega
  have pay : 2*(2:ℝ)^(156*k+508) ≤ ((2:ℕ)^(3*2^(k+7)):ℝ) := by
    have e : 2*(2:ℝ)^(156*k+508)=(2:ℝ)^(156*k+509) := by
      rw [mul_comm,pow_succ (2:ℝ) (156*k+508)]
    rw [e]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) expLe
  have pcap : (2:ℝ)^(2^(3*2^(k+7))) ≤ (p:ℝ) := by exact_mod_cast large
  have loglo := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) pcap
  rw [Real.log_pow] at loglo
  have hlog : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have a0 : 0 ≤ ((2^(3*2^(k+7)) : ℕ):ℝ) := Nat.cast_nonneg _
  exact cost.trans (le_trans (by nlinarith only [pay,mul_nonneg a0 (sub_nonneg.mpr hlog)]) loglo)

end E138Regularity.Higher
