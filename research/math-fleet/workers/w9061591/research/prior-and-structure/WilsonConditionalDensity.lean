import WilsonLocalEnergy
import WilsonHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform one-link Wilson density estimates

All the other link variables may be fixed arbitrarily. At a fixed coupling
the comparison factor depends on neither the lattice size nor the frozen
configuration or the gauge group. It retains its explicit coupling dependence.
-/

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory

/-- The arithmetic comparison holds for any integrable strictly positive
density with a pairwise oscillation bound on a probability space. -/
theorem normalized_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℝ) (hi : Integrable w μ) {K : ℝ} (hk : 0 < K)
    (hz : 0 < ∫ v, w v ∂μ) (osc : ∀ u v, w u ≤ K*w v) (u : X) :
    K⁻¹ ≤ w u / (∫ v, w v ∂μ) ∧ w u / (∫ v, w v ∂μ) ≤ K := by
  have upper : w u ≤ K * (∫ v, w v ∂μ) := by
    calc
      _ = ∫ _v : X, w u ∂μ := by simp
      _ ≤ ∫ v, K*w v ∂μ := integral_mono (integrable_const _) (hi.const_mul K) (osc u)
      _ = _ := integral_const_mul _ _
  have lower : (∫ v, w v ∂μ) ≤ K*w u := by
    calc
      _ ≤ ∫ _v : X, K*w u ∂μ := integral_mono hi (integrable_const _) (fun v => osc v u)
      _ = _ := by simp
  constructor
  · rw [← one_div]
    apply (div_le_div_iff₀ hk hz).mpr
    simpa only [one_mul,mul_comm (w u)] using lower
  · exact (div_le_iff₀ hz).mpr upper

noncomputable def linkWeight {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l)
    (e : Site l × Axis) (u : g.image) : ℝ :=
  Real.exp (-β * wilsonEnergy (Function.update U e u))

private theorem update_continuous {g : GaugeGroup} {l : ℕ+}
    (U : Configuration g l) (e : Site l × Axis) :
    Continuous (fun u : g.image => Function.update U e u) := by
  apply continuous_pi
  intro k
  by_cases h : k=e
  · subst k
    simpa only [Function.update_self] using (continuous_id : Continuous (fun u : g.image => u))
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : g.image => U k))

theorem linkWeight_continuous {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l)
    (e : Site l × Axis) : Continuous (linkWeight β U e) :=
  Real.continuous_exp.comp (continuous_const.mul
    (WilsonNormalization.energy_continuous.comp (update_continuous U e)))

theorem conditional_density_bounds {g : GaugeGroup} {l : ℕ+} (β : ℝ)
    (μ : Measure g.image) [IsProbabilityMeasure μ] (U : Configuration g l)
    (e : Site l × Axis) (u : g.image) :
    (Real.exp (12*|β|))⁻¹ ≤ linkWeight β U e u / (∫ v, linkWeight β U e v ∂μ) ∧
    linkWeight β U e u / (∫ v, linkWeight β U e v ∂μ) ≤ Real.exp (12*|β|) := by
  have := WilsonHaar.compact_image g
  have hi : Integrable (linkWeight β U e) μ :=
    (linkWeight_continuous β U e).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hz : 0 < ∫ v, linkWeight β U e v ∂μ := integral_exp_pos hi
  have bound (x y : g.image) : linkWeight β U e x ≤ Real.exp (12*|β|) * linkWeight β U e y := by
    apply boltzmann_local_comparison β e
    intro k hk
    simp only [Function.update_of_ne hk]
  exact normalized_bounds μ _ hi (Real.exp_pos _) hz bound u

end W9061591.WilsonLocalEnergy
