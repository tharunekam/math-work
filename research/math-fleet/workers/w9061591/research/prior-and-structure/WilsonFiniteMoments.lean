import WilsonHaar
import WilsonNormalization
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace W9061591.WilsonFinite

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

variable {g : GaugeGroup} {l : ℕ+}

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

theorem prior_ac_law (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (Measure.pi (fun _ : Site l × Axis => haar)) ≪ wilsonLaw g l β haar := by
  have := image_sc g
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let w : Configuration g l → ℝ := fun U => Real.exp (-β * wilsonEnergy U)
  let Z := ∫ U, w U ∂prior
  have hz : 0 < Z := WilsonNormalization.partition_pos β prior
  change prior ≪ prior.withDensity (fun U => ENNReal.ofReal (w U/Z))
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    exact ((Real.continuous_exp.comp (continuous_const.mul WilsonNormalization.energy_continuous)).div_const Z).measurable
  · filter_upwards with U
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hz)).ne'

theorem law_ac_prior (β : ℝ) (haar : Measure g.image) :
    wilsonLaw g l β haar ≪ (Measure.pi (fun _ : Site l × Axis => haar)) :=
  withDensity_absolutelyContinuous _ _

theorem law_open_positive (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar]
    {s : Set (Configuration g l)} (hs : IsOpen s) (hn : s.Nonempty) :
    0 < wilsonLaw g l β haar s := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  have hp : 0 < prior s := hs.measure_pos prior hn
  exact pos_iff_ne_zero.mpr (fun h => hp.ne' (prior_ac_law β haar h))

theorem law_has_full_support (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [Measure.IsOpenPosMeasure haar] : Measure.IsOpenPosMeasure (wilsonLaw g l β haar) :=
  ⟨fun _ hopen hn => (law_open_positive β haar hopen hn).ne'⟩

theorem integrable_moment (C : WilsonFamily g) (hr : WilsonRegularity C)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) :
    Integrable (fun U => ∏ i, C.insertion N p (v i) (x i) U)
      (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
  have := C.probability
  have := WilsonHaar.compact_image g
  have := WilsonNormalization.law_probability (l := C.period p * C.denominator N) (C.beta N p) C.haar
  have := image_sc g
  have hprod : Continuous (fun U => ∏ i, C.insertion N p (v i) (x i) U) := by
    exact continuous_finsetProd _ (fun i _ => hr.continuous N p (v i) (x i))
  exact hprod.integrable_of_hasCompactSupport isClosed_closure.isCompact

theorem squared_fluctuation_pos (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar]
    (f : Configuration g l → ℂ) (hf : Continuous f)
    {U V : Configuration g l} (different : f U ≠ f V) (c : ℂ) :
    0 < ∫ u, ‖f u-c‖^2 ∂wilsonLaw g l β haar := by
  have := WilsonHaar.compact_image g
  have := WilsonNormalization.law_probability (l := l) β haar
  have := law_has_full_support (l := l) β haar
  have := image_sc g
  have hsome : ∃ x, f x ≠ c := by
    by_cases h : f U = c
    · exact ⟨V,fun e => different (h.trans e.symm)⟩
    · exact ⟨U,h⟩
  obtain ⟨x,hx⟩ := hsome
  have hg : Continuous (fun y => ‖f y-c‖^2) := ((hf.sub continuous_const).norm).pow 2
  apply hg.integral_pos_of_hasCompactSupport_nonneg_nonzero isClosed_closure.isCompact (fun _ => sq_nonneg _) (x := x)
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

end W9061591.WilsonFinite
