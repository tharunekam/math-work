import WilsonOneLinkTranslation
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped ENNReal

private theorem averaged_translate {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    (haar : Measure G) (μ : Measure X) [IsProbabilityMeasure haar] [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant haar] (p : X → G) (hp : Measurable p) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ h, ∫⁻ x, f (h * p x) ∂μ ∂haar) = ∫⁻ h, f h ∂haar := by
  have joint : Measurable (Function.uncurry fun (h : G) (x : X) => f (h*p x)) :=
    hf.comp (measurable_fst.mul (hp.comp measurable_snd))
  rw [lintegral_lintegral_swap joint.aemeasurable]
  have inner (x : X) : (∫⁻ h, f (h*p x) ∂haar) = ∫⁻ h, f h ∂haar :=
    (WilsonGauge.probability_mul_right haar (p x)).lintegral_comp hf
  simp only [inner,lintegral_const,measure_univ,mul_one]

/-- A uniform one-link density comparison transfers to every equivariant observable. -/
theorem equivariant_marginal_bounds {g : GaugeGroup} {l : ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (e : Site l × Axis) (p : Configuration g l → g.image) (hp : Measurable p)
    (equivariant : ∀ (a : g.image) U, p (translate e a U) = a * p U)
    (f : g.image → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂haar) ≤ ENNReal.ofReal (Real.exp (12*|β|)) *
      (∫⁻ U, f (p U) ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, f (p U) ∂wilsonLaw g l β haar) ≤
      ENNReal.ofReal (Real.exp (12*|β|)) * (∫⁻ a, f a ∂haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let K := ENNReal.ofReal (Real.exp (12*|β|))
  let M := ∫⁻ U, f (p U) ∂μ
  let A := fun h : g.image => ∫⁻ U, f (h*p U) ∂μ
  have hm : Measurable A :=
    (hf.comp (measurable_fst.mul (hp.comp measurable_snd))).lintegral_prod_right'
  have avg : (∫⁻ h, A h ∂haar) = ∫⁻ h, f h ∂haar := averaged_translate haar μ p hp f hf
  have each (h : g.image) : A h ≤ K*M ∧ M ≤ K*A h := by
    have t := law_translate_comparison β haar e h (f ∘ p) (hf.comp hp)
    simpa only [A,M,Function.comp_apply,equivariant] using t
  constructor
  · rw [← avg]
    calc
      _ ≤ ∫⁻ _ : g.image, K*M ∂haar := lintegral_mono fun h => (each h).1
      _ = _ := by simp [M,K,μ]
  · change M ≤ K * _
    rw [← avg, ← lintegral_const_mul K hm]
    calc
      _ = ∫⁻ _ : g.image, M ∂haar := by simp
      _ ≤ _ := lintegral_mono fun h => (each h).2

end W9061591.WilsonLocalEnergy
end
