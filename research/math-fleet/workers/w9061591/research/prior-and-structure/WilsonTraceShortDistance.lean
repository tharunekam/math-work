import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace W9061591.WilsonShortDistance
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set
open scoped Topology

noncomputable def traceScale (r : ℝ) := r^8 * (Real.log r⁻¹)^2

theorem traceScale_nonneg (r : ℝ) : 0 ≤ traceScale r := by
  unfold traceScale
  positivity

theorem traceScale_tendsto : Tendsto traceScale (𝓝 0) (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ => r*Real.log r) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto (0:ℝ))
  have h := ((show Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) from tendsto_id).pow 6).mul (hl.pow 2)
  have eq : traceScale = fun r : ℝ => r^6*(r*Real.log r)^2 := by
    funext r
    rw [traceScale,Real.log_inv]
    ring
  simpa only [eq,zero_pow (by decide : (6:ℕ)≠0),zero_mul] using h

theorem trace_product_limit {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (law : T.TraceTest) :
    Tendsto (fun r => traceScale r*‖T.traceTwo r‖) (𝓝[>] (0:ℝ))
      (𝓝 (3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4)) := by
  have cv := law.shortDistance.norm
  have pos (r : ℝ) : 0 ≤ r^8 * (Real.log r⁻¹)^2 := mul_nonneg (by positivity) (sq_nonneg _)
  simpa only [traceScale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _),
    Complex.norm_real,abs_of_pos law.amplitudePositive] using cv

theorem trace_lower_bound {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (law : T.TraceTest) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4)/2 < traceScale r*‖T.traceTwo r‖ := by
  exact (trace_product_limit law).eventually
    (eventually_gt_nhds (show (3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4)/2 <
      3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4 by linarith [law.amplitudePositive]))

theorem trace_norm_diverges {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (law : T.TraceTest) : Tendsto (fun r => ‖T.traceTwo r‖) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  let A := 3*(Module.finrank ℝ g.lieAlgebra : ℝ)/Real.pi^4
  have positive : 0 < A/2 := by dsimp [A]; linarith [law.amplitudePositive]
  have small : Tendsto (fun r => traceScale r*b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (traceScale_tendsto.mono_left nhdsWithin_le_nhds).mul_const b
  filter_upwards [small.eventually (eventually_lt_nhds positive),trace_lower_bound law] with r hr hl
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (le_of_not_ge hn) (traceScale_nonneg r)
  exact (not_le_of_gt hl) (h.trans hr.le)

theorem no_bounded_selected_profile {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (law : T.TraceTest) (B : ℝ) : ¬ ∀ᶠ r : ℝ in 𝓝[>] 0, ‖T.traceTwo r‖ ≤ B := by
  intro bounded
  have both := bounded.and ((trace_norm_diverges law).eventually (eventually_gt_atTop B))
  obtain ⟨r,lo,hi⟩ := both.exists
  exact (not_lt_of_ge lo) hi

end W9061591.WilsonShortDistance
