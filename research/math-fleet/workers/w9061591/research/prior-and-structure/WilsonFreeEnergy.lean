import WilsonNormalization
import WilsonHaar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The finite Wilson free-energy bound

Tilting normalized Haar by exp(-β S) makes the expectation of exp(β S)
exactly the reciprocal partition function. Jensen's inequality estimates
the average finite Wilson action from the normalizing constant.
-/

namespace W9061591.WilsonFreeEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped ENNReal

theorem exponential_tilt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : X → ℝ) (hs : Measurable s)
    {Z : ℝ} (hZ : 0 < Z) :
    (∫ x, Real.exp (s x) ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-s x)/Z))) = Z⁻¹ := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-s x)/Z)) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hs.neg).div_const Z)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have cancel (x : X) : (ENNReal.ofReal (Real.exp (-s x)/Z)).toReal • Real.exp (s x) = Z⁻¹ := by
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul,
      Real.exp_neg, div_eq_mul_inv]
    calc
      _ = (Real.exp (s x))⁻¹ * Real.exp (s x) * Z⁻¹ := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul]
  simp only [cancel,integral_const,measureReal_univ,one_smul]

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

theorem energy_le_free_energy {g : GaugeGroup} {l : ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    β * (∫ U, wilsonEnergy U ∂wilsonLaw g l β haar) ≤
      -Real.log (∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
        ∂Measure.pi (fun _ : Site l × Axis => haar)) := by
  have := image_sc g
  have := WilsonHaar.compact_image g
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior
  have hz : 0 < Z := WilsonNormalization.partition_pos β prior
  let s := fun U : Configuration g l => β * wilsonEnergy U
  have hs : Continuous s := continuous_const.mul WilsonNormalization.energy_continuous
  have hi : Integrable s μ := hs.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hix : Integrable (Real.exp ∘ s) μ :=
    (Real.continuous_exp.comp hs).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have jensen := Real.convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun U => Set.mem_univ (s U)) hi hix
  have tilt : (∫ U, Real.exp (s U) ∂μ) = Z⁻¹ := by
    simpa only [μ,wilsonLaw,prior,s,neg_mul] using exponential_tilt prior s hs.measurable hz
  rw [tilt] at jensen
  have hj := Real.log_le_log (Real.exp_pos _) jensen
  rw [Real.log_exp,Real.log_inv] at hj
  change (∫ U, β * wilsonEnergy U ∂μ) ≤ -Real.log Z at hj
  rwa [integral_const_mul] at hj

end W9061591.WilsonFreeEnergy
