import WilsonEquivariantLaw

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped ENNReal

/-- Only the first translation must leave the second observable fixed.
After averaging the first coordinate, its value disappears from the integrand. -/
theorem pair_marginal_bounds {g : GaugeGroup} {l : ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (e₁ e₂ : Site l × Axis) (p q : Configuration g l → g.image) (hp : Measurable p) (hq : Measurable q)
    (shift₁ : ∀ a U, p (translate e₁ a U) = a * p U)
    (quiet : ∀ a U, q (translate e₁ a U) = q U)
    (shift₂ : ∀ a U, q (translate e₂ a U) = a * q U)
    (F : g.image × g.image → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ b, ∫⁻ a, F (a,b) ∂haar ∂haar) ≤ (ENNReal.ofReal (Real.exp (12*|β|)))^2 *
      (∫⁻ U, F (p U,q U) ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, F (p U,q U) ∂wilsonLaw g l β haar) ≤ (ENNReal.ofReal (Real.exp (12*|β|)))^2 *
      (∫⁻ b, ∫⁻ a, F (a,b) ∂haar ∂haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let K := ENNReal.ofReal (Real.exp (12*|β|))
  let aux := fun b : g.image => ∫⁻ a, F (a,b) ∂haar
  have maux : Measurable aux :=
    (hF.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  let H := ∫⁻ b, aux b ∂haar
  let Y := ∫⁻ U, aux (q U) ∂μ
  let M := ∫⁻ U, F (p U,q U) ∂μ
  let A := fun a : g.image => ∫⁻ U, F (a*p U,q U) ∂μ
  have joint : Measurable (Function.uncurry fun (a : g.image) (U : Configuration g l) => F (a*p U,q U)) :=
    hF.comp ((measurable_fst.mul (hp.comp measurable_snd)).prodMk (hq.comp measurable_snd))
  have mA : Measurable A := joint.lintegral_prod_right'
  have avg : (∫⁻ a, A a ∂haar) = Y := by
    change (∫⁻ a, ∫⁻ U, F (a*p U,q U) ∂μ ∂haar) = _
    rw [lintegral_lintegral_swap joint.aemeasurable]
    apply lintegral_congr
    intro U
    exact (WilsonGauge.probability_mul_right haar (p U)).lintegral_comp
      (hF.comp (measurable_id.prodMk measurable_const))
  have each (a : g.image) : A a ≤ K*M ∧ M ≤ K*A a := by
    have compare := law_translate_comparison β haar e₁ a (fun U => F (p U,q U)) (hF.comp (hp.prodMk hq))
    simpa only [A,M,shift₁,quiet] using compare
  have lower : Y ≤ K*M := by
    rw [← avg]
    calc
      _ ≤ ∫⁻ _ : g.image, K*M ∂haar := lintegral_mono fun a => (each a).1
      _ = _ := by simp
  have upper : M ≤ K*Y := by
    rw [← avg,← lintegral_const_mul K mA]
    calc
      _ = ∫⁻ _ : g.image, M ∂haar := by simp
      _ ≤ _ := lintegral_mono fun a => (each a).2
  have second : H ≤ K*Y ∧ Y ≤ K*H := equivariant_marginal_bounds β haar e₂ q hq shift₂ aux maux
  change H ≤ K^2*M ∧ M ≤ K^2*H
  constructor
  · calc
      H ≤ K*Y := second.1
      _ ≤ K*(K*M) := by gcongr <;> exact lower
      _ = _ := by rw [pow_two,mul_assoc]
  · calc
      M ≤ K*Y := upper
      _ ≤ K*(K*H) := by gcongr <;> exact second.2
      _ = _ := by rw [pow_two,mul_assoc]

end W9061591.WilsonLocalEnergy
end
