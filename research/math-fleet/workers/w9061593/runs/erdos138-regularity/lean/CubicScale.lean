import CubicParameters
import CubicReserves

namespace E138Regularity.Cubic

open OMA.E138Regularity

private theorem cube_gain_pos (k : ℕ) : 0 < stepGain k := by
  unfold stepGain
  positivity

private theorem cube_gain_le_one {k : ℕ} (hk : 4 ≤ k) : stepGain k ≤ 1 := by
  apply (gain_le_cubic_length_exponent hk).trans
  apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) 346)).mpr
  simpa only [one_mul] using (show (1:ℝ) ≤ 2^346 from one_le_pow₀ (by norm_num))

/-- The registered one-step reserve already supplies the size hypothesis of
the cubic inverse and its phase-freezing window, before any iteration. -/
theorem admissible_cubic_scales {k : ℕ} (hk : 4 ≤ k) {M p : ℝ}
    (hM : 1 ≤ M) (hp : M ≤ p) (reserve : (stepGain k)⁻¹ ≤ stepGain k * M^(stepGain k)) :
    inverseCost ≤ Real.log p ∧ 64 * Real.exp ((2:ℝ)^280) ≤ M^(stepGain k) := by
  let B : ℝ := 2^280
  let θ := stepGain k
  have θpos : 0 < θ := cube_gain_pos _
  have θsmall : θ ≤ 1 := cube_gain_le_one hk
  have pay : 64*θ ≤ 1/Real.exp B := by
    simpa only [one_div,Real.exp_neg] using gain_pays_cubic_bias hk
  have prod : (64*θ)*Real.exp B ≤ 1 := (le_div_iff₀ (Real.exp_pos B)).mp pay
  have inv : 64*Real.exp B ≤ 1/θ := (le_div_iff₀ θpos).mpr (by
    calc (64*Real.exp B)*θ = (64*θ)*Real.exp B := by ring
         _ ≤ 1 := prod)
  have scaleBound : 64*Real.exp B ≤ M^θ :=
    inv.trans ((show 1/θ ≤ θ*M^θ by simpa only [one_div] using reserve).trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hM) _) θsmall))
  refine ⟨?_,scaleBound⟩
  have exp_le : Real.exp B ≤ p := calc
    _ ≤ 64*Real.exp B := by linarith [Real.exp_pos B]
    _ ≤ M^θ := scaleBound
    _ ≤ M^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hM θsmall
    _ ≤ p := by simpa only [Real.rpow_one] using hp
  calc inverseCost ≤ B := inverseCost_bounds.2
       _ = Real.log (Real.exp B) := (Real.log_exp _).symm
       _ ≤ Real.log p := Real.log_le_log (Real.exp_pos _) exp_le

/-- Every long retained window has length at least the length prescribed by
the registered step after first taking a quarter power then applying the
degree-two freezing exponent. -/
theorem cubic_window_scale {k : ℕ} (hk : 4 ≤ k) {M L : ℝ} (hM : 1 ≤ M)
    (long : M^(1/(2:ℝ)^280) ≤ L) :
    M^(stepGain k) ≤ L^(1/(4*(2:ℝ)^64)) := by
  have monotone := Real.rpow_le_rpow_of_exponent_le hM (gain_le_cubic_length_exponent hk)
  have prod : (2:ℝ)^280 * (4*2^64) = 2^346 := by
    rw [show (4:ℝ)=2^2 by norm_num, ← pow_add, ← pow_add]
  have exps : (1/(2:ℝ)^280) * (1/(4*2^64)) = 1/2^346 := by
    rw [div_mul_div_comm,one_mul,prod]
  apply monotone.trans
  rw [← exps, Real.rpow_mul (zero_le_one.trans hM)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hM) _) long (by positivity)

end E138Regularity.Cubic
