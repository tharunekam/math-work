import WilsonRunningFlatness
import WilsonTraceVariance

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy WilsonLocalEnergy MeasureTheory ProbabilityTheory Filter

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

theorem trace_variance_energy {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (d : Directions) :
    variance (fun U : Configuration g l => traceReal (plaquette U x d.val.1 d.val.2))
      (wilsonLaw g l β haar) ≤ 12*((g.n+1 : ℕ) : ℝ)^2*averageAction l β haar := by
  have := image_sc g
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let D : ℝ := ((g.n+1 : ℕ) : ℝ)
  have Dpos : 0 < D := by dsimp [D]; positivity
  let p := fun U : Configuration g l => plaquette U x d.val.1 d.val.2
  have cp : Continuous p := by dsimp [p,plaquette]; fun_prop
  let f := fun U => traceReal (p U)
  let w := fun U => action (p U)
  have cf : Continuous f := (traceReal_continuous g).comp cp
  have cw : Continuous w := (action_continuous g).comp cp
  have sq : ∀ U, (f U-D)^2 ≤ (2*D^2)*w U := by
    intro U
    have hw := WilsonNormalization.action_term_bounds (p U)
    change 0 ≤ w U ∧ w U ≤ 2 at hw
    have he : f U-D = -D*w U := by
      change (p U).val.val.trace.re - D = -D*(1-(p U).val.val.trace.re/D)
      field_simp [Dpos.ne']
      <;> ring
    rw [he]
    have ht : (w U)^2 ≤ 2*w U := by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg D)]
  calc
    variance f μ ≤ ∫ U, (f U-D)^2 ∂μ := by
      rw [← variance_sub_const cf.aestronglyMeasurable D]
      exact variance_le_expectation_sq (cf.aestronglyMeasurable.sub aestronglyMeasurable_const)
    _ ≤ ∫ U, (2*D^2)*w U ∂μ := integral_mono
      (((cf.sub continuous_const).pow 2).integrable_of_hasCompactSupport isClosed_closure.isCompact)
      ((continuous_const.mul cw).integrable_of_hasCompactSupport isClosed_closure.isCompact) sq
    _ = (2*D^2)*(∫ U, w U ∂μ) := integral_const_mul _ _
    _ ≤ (2*D^2)*(6*averageAction l β haar) :=
      mul_le_mul_of_nonneg_left (plaquette_action_bound β haar x d) (by positivity)
    _ = _ := by change _ = 12*D^2*_; ring

theorem running_trace_variance_vanishes {g : GaugeGroup} {C : WilsonFamily g} (reg : WilsonRegularity C)
    {δ : ℝ} (pos : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    ∀ (p : ℕ) (x : Site (C.period p*C.denominator N)) (d : Directions),
      variance (fun U => traceReal (plaquette U x d.val.1 d.val.2))
        (wilsonLaw g _ (C.beta N p) C.haar) < δ := by
  have := C.probability
  have := C.invariantHaar
  let K : ℝ := 12*((g.n+1 : ℕ) : ℝ)^2
  have Kpos : 0 < K := by dsimp [K]; positivity
  obtain ⟨B,hB⟩ := eventually_small_average g C.haar (div_pos pos Kpos)
  filter_upwards [running_uniformly_large reg B] with N hN
  intro p x d
  have hA := hB _ (hN p) (C.period p * C.denominator N)
  have small : K*averageAction (C.period p*C.denominator N) (C.beta N p) C.haar < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ Kpos).mp hA
  exact (trace_variance_energy (C.beta N p) C.haar x d).trans_lt small

end W9061591.WilsonUV
