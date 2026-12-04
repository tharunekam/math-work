module

public import LogEulerTail

@[expose] public section

namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Only a real-axis leading term is required: t^k exp(L(t)) tending to a
positive constant forces L(t)/log(1/t) to tend to k. -/
theorem normalized_log_of_real_pole (L : ℝ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (L t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => L t / Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have hd : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp pole
  have hcorr : Tendsto (fun t : ℝ => Real.log (t^k * Real.exp (L t)) / Real.log (1/t))
      (𝓝[>] 0) (𝓝 0) := hlog.div_atTop hd
  have hconst : Tendsto (fun _ : ℝ => (k:ℝ)) (𝓝[>] 0) (𝓝 (k:ℝ)) := tendsto_const_nhds
  have hcomb := hconst.add hcorr
  rw [add_zero] at hcomb
  apply hcomb.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hd.eventually (eventually_gt_atTop 0)] with t ht htlog
  simp only [Pi.add_apply, Real.log_mul (pow_ne_zero _ ht.ne') (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,one_div,Real.log_inv] at *
  have hn : Real.log t ≠ 0 := by linarith
  field_simp
  <;> ring

/-- A positive arithmetic Euler-product pole with summable first terms and a square
majorant gives the leading coefficient of the prime (closed-point) terms alone. -/
theorem first_terms_of_pole {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ) (k : ℕ) {c : ℝ}
    (hc : 0 < c) (hb : Summable b)
    (small : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (major : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i)
    (sum : ∀ t > 0, Summable (x t))
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (∑' i, -Real.log (1-x t i)))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i)/Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have full := normalized_log_of_real_pole (fun t => ∑' i, -Real.log (1-x t i)) k hc pole
  have er := normalized_remainder_tendsto_zero x b small major hb
  have h := full.sub er
  rw [sub_zero] at h
  apply h.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have hr : Summable (fun i => remainder (x t i)) := by
    apply Summable.of_nonneg_of_le (fun i => (remainder_bounds (small t ht i).1 (small t ht i).2).1)
      (fun i => ((remainder_bounds (small t ht i).1 (small t ht i).2).2).trans
        (show 2 * (x t i)^2 ≤ 2*b i by linarith [major t ht i])) (hb.mul_left 2)
  have heq : (fun i => -Real.log (1-x t i)) = fun i => x t i + remainder (x t i) := by
    funext i
    unfold remainder
    ring
  simp only [Pi.sub_apply,heq,(sum t ht).tsum_add hr,add_div,add_sub_cancel_right]

end ProfiniteDomain.LogEulerTail
