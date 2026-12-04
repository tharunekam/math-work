module

public import Mathlib

@[expose] public section

namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Error when the logarithm of an Euler factor is replaced by its first term. -/
noncomputable def remainder (x : ℝ) : ℝ := -Real.log (1-x) - x

theorem remainder_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 ≤ remainder x ∧ remainder x ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hinv := Real.one_sub_inv_le_log_of_pos hp
  unfold remainder
  constructor
  · linarith
  · have hh : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      have := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)
      nlinarith
    linarith

/-- A summable square majorant controls the entire infinite Euler-log tail by a fixed
constant, independently of the real parameter tending to the convergence boundary. -/
theorem tsum_remainder_bounds {ι : Type*} (x b : ι → ℝ)
    (hc : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) (hb : ∀ i, (x i)^2 ≤ b i) (h : Summable b) :
    0 ≤ ∑' i, remainder (x i) ∧ (∑' i, remainder (x i)) ≤ ∑' i, 2 * b i := by
  have h0 (i : ι) := (remainder_bounds (hc i).1 (hc i).2).1
  have h2 (i : ι) : remainder (x i) ≤ 2*b i :=
    ((remainder_bounds (hc i).1 (hc i).2).2).trans (by linarith [hb i])
  have hs : Summable (fun i => 2*b i) := h.mul_left 2
  have hr : Summable (fun i => remainder (x i)) := .of_nonneg_of_le h0 h2 hs
  exact ⟨tsum_nonneg h0, hr.tsum_le_tsum h2 hs⟩

/-- In particular these higher Euler-log terms contribute zero to logarithmic
component growth. One only needs a common summable square majorant. -/
theorem normalized_remainder_tendsto_zero {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ)
    (hc : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (hb : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i) (h : Summable b) :
    Tendsto (fun t : ℝ => (∑' i, remainder (x t i)) / Real.log (1/t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Real.log (1/t) := hl.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => (∑' i, 2*b i) / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht,hd] with t ht hd
    exact div_nonneg (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).1 hd.le
  · filter_upwards [ht,hd] with t ht hd
    exact div_le_div_of_nonneg_right (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).2 hd.le

end ProfiniteDomain.LogEulerTail
