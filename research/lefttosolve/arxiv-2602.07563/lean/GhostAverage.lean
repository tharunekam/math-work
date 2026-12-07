import Mathlib

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace WastlundGhostAverage

/-- Average the conditional small-rate estimate using only the ordinary
board cutoff's (d+1)-st moment. Both integrals refer to the same board. -/
theorem averageError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h c : ℝ)
    (d : ℕ) (B : Ω → ℝ) (A L : Ω → ℂ)
    (hA : Integrable A μ) (hL : Integrable L μ)
    (hB : Integrable (fun ω => B ω ^ (d+1)) μ)
    (err : ∀ᵐ ω ∂μ, ‖A ω - L ω‖ ≤ h * B ω ^ (d+1) * c) :
    ‖(∫ ω, A ω ∂μ) - (∫ ω, L ω ∂μ)‖ ≤
      h * (∫ ω, B ω ^ (d+1) ∂μ) * c := by
  have hi : Integrable (fun ω => (h*c) * B ω ^ (d+1)) μ := hB.const_mul _
  rw [← integral_sub hA hL]
  calc
    _ ≤ ∫ ω, (h*c) * B ω^(d+1) ∂μ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [err] with ω hω
      calc
        _ ≤ h * B ω^(d+1) * c := hω
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

/-- A uniform linear error yields the one-sided ghost-rate limit. -/
theorem rightLimit (A : ℝ → ℂ) (L : ℂ) (c : ℝ)
    (err : ∀ h, 0 < h → ‖A h - L‖ ≤ h*c) :
    Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖A h - L‖ ≤ h*c := hp.mono fun h hh => err h hh
  have ht : Tendsto (fun h : ℝ => h*c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => h*c) := by fun_prop
    have ht₀ : Tendsto (fun h : ℝ => h*c) (𝓝[>] (0:ℝ)) (𝓝 (0*c)) := hc.continuousWithinAt
    simpa using ht₀
  have hd : Tendsto (fun h : ℝ => A h - L) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero_norm' he ht
  simpa only [sub_add_cancel, zero_add] using hd.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => L) (𝓝[>] (0:ℝ)) (𝓝 L))

end WastlundGhostAverage
