import W34MellinCauchy

/-! A continuous representative of the endpoint Mellin kernel and its period-one base integral. -/

noncomputable section

open MeasureTheory Set
open scoped Interval
open Real W34MellinCauchy

namespace W34MellinKernel

def kernel (x : ℝ) : ℝ :=
  π^2 * Real.sinc (π*x)^2 / (1 + |Real.cos (π*x)|)

def periodKernel (n x : ℝ) : ℝ := kernel x / Real.sinc (π*x/n)^2

theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  exact (continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).div
    (continuous_const.add ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs))
    (fun x => by positivity)

theorem kernel_nonnegative (x : ℝ) : 0 ≤ kernel x := by unfold kernel; positivity

theorem kernel_eq_loss {x : ℝ} (hx : x ≠ 0) : kernel x = endpointLoss x / x^2 := by
  have hpx := mul_ne_zero Real.pi_ne_zero hx
  have hd : 1 + |Real.cos (π*x)| ≠ 0 := by positivity
  have hid : Real.sin (π*x)^2 = (1-|Real.cos (π*x)|)*(1+|Real.cos (π*x)|) := by
    nlinarith [Real.sin_sq_add_cos_sq (π*x), sq_abs (Real.cos (π*x))]
  unfold kernel endpointLoss
  rw [Real.sinc_of_ne_zero hpx]
  field_simp [hpx, hd, hx, Real.pi_ne_zero]
  nlinarith [hid]

theorem sinc_pos_up_to_half_pi {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2) : 0 < Real.sinc x := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  · rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (hx'.trans_lt (by linarith [Real.pi_pos]))) hp

theorem periodKernel_integrable {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (periodKernel n) volume 0 (n/2) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by positivity)
  apply kernel_continuous.continuousOn.div
    (((Real.continuous_sinc.comp ((continuous_const.mul continuous_id).div_const n)).pow 2).continuousOn)
  intro x hx
  apply pow_ne_zero 2
  exact (sinc_pos_up_to_half_pi (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) hn.le)
    ((div_le_iff₀ hn).2 (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2)]))).ne'

theorem periodKernel_one {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    periodKernel 1 x = π^2 / (1+Real.cos (π*x)) := by
  have h0 := mul_nonneg Real.pi_pos.le hx.1
  have h1 : π*x ≤ π/2 := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2)]
  have hp := sinc_pos_up_to_half_pi h0 h1
  have hc := Real.cos_nonneg_of_mem_Icc (⟨by linarith [Real.pi_pos], h1⟩ :
    π*x ∈ Icc (-(π/2)) (π/2))
  unfold periodKernel kernel
  rw [div_one, abs_of_nonneg hc]
  field_simp [hp.ne', (show 1+Real.cos (π*x) ≠ 0 by linarith)]

theorem periodKernel_one_integral : (∫ x in 0..(1/2:ℝ), periodKernel 1 x) = π := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 (1/2:ℝ)) :
      HasDerivAt (fun u : ℝ => π * Real.tan (π*u/2)) (periodKernel 1 x) x := by
    rw [uIcc_of_le (by norm_num)] at hx
    have h0 := mul_nonneg Real.pi_pos.le hx.1
    have h1 : π*x ≤ π/2 := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2)]
    have hc : 0 < Real.cos (π*x/2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hv : HasDerivAt (fun u : ℝ => π*u/2) (π/2) x := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul π).div_const 2)
    have ha := ((Real.hasDerivAt_tan hc.ne').comp x hv).const_mul π
    have he : π * ((1 / Real.cos (π*x/2)^2) * (π/2)) = periodKernel 1 x := by
      rw [periodKernel_one hx]
      have ht := Real.cos_two_mul (π*x/2)
      rw [show 2*(π*x/2) = π*x by ring] at ht
      have hc' : 1+Real.cos (π*x) ≠ 0 := by nlinarith [sq_pos_of_pos hc]
      field_simp [hc.ne', hc']
      nlinarith only [ht]
    exact he ▸ ha
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (periodKernel_integrable (by norm_num : (0:ℝ) < 1))
  convert hi using 1
  rw [show π*(1/2:ℝ)/2 = π/4 by ring]
  simp [Real.tan_pi_div_four]

end W34MellinKernel
