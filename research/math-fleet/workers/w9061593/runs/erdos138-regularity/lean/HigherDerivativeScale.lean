import CubicReserves
import Good

namespace E138Regularity.Higher

open E138Regularity OMA.E138Regularity

def deltaExponent (k : ℕ) : ℕ := 2^(2*k+8)

noncomputable def derivativeDelta (k : ℕ) : ℝ := ((2:ℝ)^deltaExponent k)⁻¹

theorem derivative_delta_bounds (k : ℕ) : 0 < derivativeDelta k ∧ derivativeDelta k ≤ 1/2 := by
  refine ⟨by unfold derivativeDelta; positivity,?_⟩
  unfold derivativeDelta
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have big : 1 ≤ deltaExponent k := one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big)

/-- The registered cube tolerance suffices for a uniform dyadic derivative
energy threshold that is still large enough for the prime size reserve. -/
theorem derivative_fits_failure {k s : ℕ} (hs : s ≤ k) :
    2*(derivativeDelta k)^8 ≤ (tolerance k)^(2^s) := by
  have kpow : k+1 ≤ (2:ℕ)^k := Nat.lt_two_pow_self
  have pos := derivative_delta_bounds k
  have exponent : (12+4*k)*2^s ≤ deltaExponent k := by
    have cap : 12+4*k ≤ 256*2^k := by have := Nat.one_le_pow k 2 (by decide); omega
    calc (12+4*k)*2^s ≤ (256*2^k)*2^k := Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide) hs)
         _ = 2^(2*k+8) := by rw [show 2*k+8=k+k+8 by omega,pow_add,pow_add]; ring
  have base : 4096*((k+1:ℕ):ℝ)^3*(2:ℝ)^k ≤ 2^(12+4*k) := by
    have ha : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast kpow
    calc _ ≤ 4096*((2:ℝ)^k)^3*2^k := by gcongr
         _ = _ := by
           rw [show (4096:ℝ)=2^12 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
           congr 1
           omega
  have recip : ((2:ℝ)^(12+4*k))⁻¹ ≤ tolerance k := by
    unfold tolerance
    rw [one_div]
    exact inv_anti₀ (by positivity) base
  have pre : derivativeDelta k ≤ (tolerance k)^(2^s) := calc
    _ ≤ ((2:ℝ)^((12+4*k)*2^s))⁻¹ := inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) exponent)
    _ = (((2:ℝ)^(12+4*k))⁻¹)^(2^s) := by rw [pow_mul,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) recip _
  have le1 : derivativeDelta k ≤ 1 := by linarith [pos.2]
  have low : derivativeDelta k ^ 8 ≤ derivativeDelta k ^ 2 :=
    pow_le_pow_of_le_one pos.1.le le1 (by decide)
  have quadratic : 2*(derivativeDelta k)^2 ≤ derivativeDelta k := by
    nlinarith [mul_nonneg pos.1.le (sub_nonneg.mpr pos.2)]
  linarith

/-- The inverse theorem's (explicit) logarithmic prime-size condition follows
from the registered reserve at the dyadic threshold in every order. -/
theorem registered_prime_pays {k : ℕ} {M p : ℝ} (hM : 1 ≤ M) (hp : M ≤ p)
    (reserve : (stepGain k)⁻¹ ≤ stepGain k*M^(stepGain k)) :
    (2:ℝ)^220 * Real.log (3/derivativeDelta k)^12 ≤ Real.log p := by
  let e := deltaExponent k
  have positive : 0 < derivativeDelta k := (derivative_delta_bounds k).1
  have lp : 0 ≤ Real.log (3/derivativeDelta k) := Real.log_nonneg
    ((le_div_iff₀ positive).mpr (by linarith [(derivative_delta_bounds k).2]))
  have half := (derivative_delta_bounds k).2
  have delta : 3/derivativeDelta k ≤ (2:ℝ)^(e+2) := by
    unfold derivativeDelta
    rw [div_inv_eq_mul,pow_add]
    change 3*(2:ℝ)^e ≤ (2:ℝ)^e*2^2
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) e]
  have logCap : Real.log (3/derivativeDelta k) ≤ (2:ℝ)^(2*k+10) := by
    have cmp := Real.log_le_log (div_pos (by norm_num) positive) delta
    rw [Real.log_pow] at cmp
    have cb : ((e+2:ℕ):ℝ) * Real.log 2 ≤ ((e+2:ℕ):ℝ) := by
      apply mul_le_of_le_one_right (by positivity)
      linarith [Real.log_two_lt_d9]
    apply cmp.trans (cb.trans _)
    have twoE : e+2 ≤ (2:ℕ)^(2*k+10) := by
      change 2^(2*k+8)+2 ≤ 2^(2*k+10)
      rw [show 2*k+10=(2*k+8)+2 by omega,pow_add (2:ℕ) (2*k+8) 2]
      rw [show (2:ℕ)^2=4 by decide]
      have := Nat.one_le_pow (2*k+8) 2 (by decide)
      omega
    exact_mod_cast twoE
  have cost : (2:ℝ)^220*Real.log (3/derivativeDelta k)^12 ≤ (2:ℝ)^(24*k+340) := calc
    _ ≤ (2:ℝ)^220*((2:ℝ)^(2*k+10))^12 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp logCap _) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  have pay : 2*(2:ℝ)^(24*k+340) ≤ (lossExponent k:ℝ) := by
    have bound : 24*k+341 ≤ 3*2^(k+7) := by
      rw [pow_add]
      have a : k < (2:ℕ)^k := Nat.lt_two_pow_self
      have b := Nat.one_le_pow k 2 (by decide)
      rw [show (2:ℕ)^7=128 by decide]
      omega
    have pc := (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
    unfold lossExponent
    have eq : 2*(2:ℝ)^(24*k+340) = 2^(24*k+341) := by
      calc 2*(2:ℝ)^(24*k+340) = (2:ℝ)^(24*k+340)*2 := mul_comm _ _
           _ = (2:ℝ)^((24*k+340)+1) := (pow_succ _ _).symm
           _ = _ := by rfl
    rw [eq]
    exact_mod_cast pc
  have θ : stepGain k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have pcap : (2:ℝ)^(lossExponent k) ≤ p := calc
    _ = (stepGain k)⁻¹ := by rw [stepGain,inv_inv]
    _ ≤ _ := reserve
    _ ≤ M^(stepGain k) := mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hM) _) θ
    _ ≤ M^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hM θ
    _ ≤ p := by simpa only [Real.rpow_one] using hp
  have loglo := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) pcap
  rw [Real.log_pow] at loglo
  have hlog : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have Epos : 0 ≤ (lossExponent k:ℝ) := Nat.cast_nonneg _
  have compare {c e l : ℝ} (pay' : 2*c ≤ e) (ep : 0 ≤ e) (hl : 1/2 ≤ l) : c ≤ e*l := by
    nlinarith [mul_nonneg ep (sub_nonneg.mpr hl)]
  exact cost.trans ((compare pay Epos hlog).trans loglo)

end E138Regularity.Higher
