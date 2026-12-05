import W34MellinKernel

/-! Dyadic periodization of the endpoint-loss kernel. -/

noncomputable section

open MeasureTheory Set Real
open scoped Interval
open W34MellinCauchy W34MellinKernel

namespace W34MellinDyadic

theorem periodKernel_eq_sine {n x : ℝ} (hn : 0 < n) (hx : 0 < x) (hxn : x ≤ n/2) :
    periodKernel n x = (π/n)^2 * endpointLoss x / Real.sin (π*x/n)^2 := by
  have h0 : 0 < π*x/n := by positivity
  have h1 : π*x/n ≤ π/2 := (div_le_iff₀ hn).2
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxn)])
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans_lt (by linarith [Real.pi_pos]))
  unfold periodKernel
  rw [kernel_eq_loss hx.ne', Real.sinc_of_ne_zero h0.ne']
  field_simp [hs.ne', hx.ne', hn.ne', Real.pi_ne_zero]
  <;> ring

theorem reflected_loss (n : ℕ) (x : ℝ) : endpointLoss ((n:ℝ)-x) = endpointLoss x := by
  unfold endpointLoss
  rw [show π*((n:ℝ)-x) = (n:ℝ)*π-π*x by ring, Real.cos_nat_mul_pi_sub, abs_mul, abs_pow]
  simp

theorem duplicated_integrand {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ (n:ℝ)/2) :
    periodKernel (2*(n:ℝ)) x + periodKernel (2*(n:ℝ)) ((n:ℝ)-x) =
      periodKernel (n:ℝ) x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < 2*(n:ℝ) := by positivity
  let y := π*x/(2*(n:ℝ))
  have hy : 0 < y := by dsimp [y]; positivity
  have hy' : y ≤ π/4 := by
    apply (div_le_iff₀ h2).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx')]
  have hs := Real.sin_pos_of_pos_of_lt_pi hy (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show y ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith [Real.pi_pos])
  have hneg : π*((n:ℝ)-x)/(2*(n:ℝ)) = π/2-y := by
    dsimp [y]
    field_simp [hn'.ne']
    <;> ring
  have hd : π*x/(n:ℝ) = 2*y := by
    dsimp [y]
    field_simp [hn'.ne']
    <;> ring
  rw [periodKernel_eq_sine h2 hx (by linarith),
    periodKernel_eq_sine h2 (by linarith : (0:ℝ) < (n:ℝ)-x) (by linarith),
    periodKernel_eq_sine hn' hx hx', reflected_loss, hneg, hd,
    Real.sin_pi_div_two_sub, Real.sin_two_mul]
  change (π/(2*(n:ℝ)))^2 * endpointLoss x / (Real.sin y)^2 +
    (π/(2*(n:ℝ)))^2 * endpointLoss x / (Real.cos y)^2 =
    (π/(n:ℝ))^2 * endpointLoss x / (2*Real.sin y*Real.cos y)^2
  have hfrac : 1/Real.sin y^2 + 1/Real.cos y^2 =
      1/(Real.sin y^2*Real.cos y^2) := by
    field_simp [hs.ne', hc.ne']
    nlinarith only [Real.sin_sq_add_cos_sq y]
  calc
    _ = (π/(2*(n:ℝ)))^2 * endpointLoss x * (1/Real.sin y^2 + 1/Real.cos y^2) := by ring
    _ = _ := by
      rw [hfrac]
      field_simp [hn'.ne', hs.ne', hc.ne']
      <;> ring

theorem duplicated_integral {n : ℕ} (hn : 0 < n) :
    (∫ x in 0..(n:ℝ), periodKernel (2*(n:ℝ)) x) =
      ∫ x in 0..(n:ℝ)/2, periodKernel (n:ℝ) x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let f := periodKernel (2*(n:ℝ))
  have hF : IntervalIntegrable f volume 0 (n:ℝ) := by
    convert periodKernel_integrable (show (0:ℝ) < 2*(n:ℝ) by positivity) using 1 <;> ring
  have hI : IntervalIntegrable f volume 0 ((n:ℝ)/2) := by
    apply hF.mono_set
    rw [uIcc_of_le (by positivity), uIcc_of_le hp.le]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hJ : IntervalIntegrable f volume ((n:ℝ)/2) (n:ℝ) := by
    apply hF.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le hp.le]
    exact Icc_subset_Icc (by positivity) le_rfl
  have hmid : (n:ℝ)-(n:ℝ)/2 = (n:ℝ)/2 := by ring
  have hR : IntervalIntegrable (fun x => f ((n:ℝ)-x)) volume 0 ((n:ℝ)/2) := by
    simpa only [sub_self, hmid] using hJ.symm.comp_sub_left (n:ℝ)
  have hex : (∫ x in 0..(n:ℝ)/2, f ((n:ℝ)-x)) = ∫ x in (n:ℝ)/2..(n:ℝ), f x := by
    rw [intervalIntegral.integral_comp_sub_left, hmid, sub_zero]
  change (∫ x in 0..(n:ℝ), f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hJ, ← hex,
    ← intervalIntegral.integral_add hI hR]
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro x hx
  exact duplicated_integrand hn hx.1 hx.2.le

theorem dyadic_integral (j : ℕ) :
    (∫ x in 0..(2:ℝ)^j/2, periodKernel ((2:ℝ)^j) x) = π := by
  induction j with
  | zero => simpa using periodKernel_one_integral
  | succ j ih =>
    have h := duplicated_integral (n := 2^j) (by positivity)
    push_cast at h
    rw [pow_succ, mul_comm ((2:ℝ)^j) 2, show 2*(2:ℝ)^j/2 = (2:ℝ)^j by ring]
    exact h.trans ih

end W34MellinDyadic
