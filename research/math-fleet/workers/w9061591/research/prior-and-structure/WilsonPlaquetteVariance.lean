import WilsonPlaquetteMarginal
import WilsonHaar
import Mathlib.Probability.Moments.Variance

/-!
# A fixed-coupling lower bound for actual finite Wilson fluctuations

For any continuous group observable, its Wilson plaquette variance is at
least its Haar variance times the inverse local comparison factor. At a
fixed coupling this applies simultaneously to every noncollapsed lattice.
-/

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem mean_minimizes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    variance f μ ≤ ∫ u, (f u-c)^2 ∂μ := by
  rw [← variance_sub_const hf c]
  exact variance_le_expectation_sq (hf.sub aestronglyMeasurable_const)

theorem variance_haar_pos {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [Measure.IsOpenPosMeasure haar] (f : g.image → ℝ) (hf : Continuous f)
    {a b : g.image} (distinct : f a ≠ f b) : 0 < variance f haar := by
  have := WilsonHaar.compact_image g
  let c := ∫ u, f u ∂haar
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ c := by
    by_cases ha : f a = c
    · exact ⟨b,fun h => distinct (ha.trans h.symm)⟩
    · exact ⟨a,ha⟩
  rw [variance_eq_integral hf.measurable.aemeasurable]
  have hc : Continuous (fun u => (f u-c)^2) := (hf.sub continuous_const).pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero isClosed_closure.isCompact
    (fun _ => sq_nonneg _) (x := x) (pow_ne_zero _ (sub_ne_zero.mpr hx))

theorem variance_comparison {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x : Site l) (i j : Axis) (distinct : i ≠ j) (f : g.image → ℝ) (hf : Continuous f) :
    variance f haar ≤ Real.exp (12*|β|) *
      variance (fun U : Configuration g l => f (plaquette U x i j)) (wilsonLaw g l β haar) := by
  have := WilsonHaar.compact_image g
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let p : Configuration g l → g.image := fun U => plaquette U x i j
  have hp : Continuous p := by dsimp [p,plaquette]; fun_prop
  let c := ∫ U, f (p U) ∂μ
  let F := fun u => (f u-c)^2
  have hF : Continuous F := (hf.sub continuous_const).pow 2
  have h1 : Integrable F haar := hF.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have h2 : Integrable (F ∘ p) μ := (hF.comp hp).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have first := (plaquette_marginal_bounds large β haar x i j distinct
    (fun u => ENNReal.ofReal (F u)) (ENNReal.measurable_ofReal.comp hF.measurable)).1
  have a : ENNReal.ofReal (∫ u, F u ∂haar) = ∫⁻ u, ENNReal.ofReal (F u) ∂haar :=
    ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have b : ENNReal.ofReal (∫ U, F (p U) ∂μ) = ∫⁻ U, ENNReal.ofReal (F (p U)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  change (∫⁻ u, ENNReal.ofReal (F u) ∂haar) ≤ _ * (∫⁻ U, ENNReal.ofReal (F (p U)) ∂μ) at first
  rw [← a, ← b, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at first
  have nonneg : 0 ≤ Real.exp (12*|β|) * (∫ U, F (p U) ∂μ) :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)
  have bound := (ENNReal.ofReal_le_ofReal_iff nonneg).mp first
  calc
    _ ≤ ∫ u, F u ∂haar := mean_minimizes hf.aestronglyMeasurable c
    _ ≤ Real.exp (12*|β|) * (∫ U, F (p U) ∂μ) := bound
    _ = _ := by
      apply congrArg (fun a : ℝ => Real.exp (12*|β|) * a)
      change (∫ U, F (p U) ∂μ) = variance (f ∘ p) μ
      exact (variance_eq_integral (hf.comp hp).measurable.aemeasurable).symm

end W9061591.WilsonLocalEnergy
