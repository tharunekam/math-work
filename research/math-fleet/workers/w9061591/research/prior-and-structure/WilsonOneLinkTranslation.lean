import WilsonGaugeLaw
import WilsonLocalEnergy

/-!
# Comparing a finite Wilson probability under a one-link translation

Every single-link left translation preserves the product Haar prior. Only
the Gibbs density changes, by at most the six-plaquette comparison factor.
-/

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped ENNReal

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

def translate {g : GaugeGroup} {l : ℕ+} (e : Site l × Axis) (h : g.image)
    (U : Configuration g l) : Configuration g l :=
  fun k => (if k = e then h else 1) * U k

set_option maxHeartbeats 1200000 in
theorem prior_translate {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (e : Site l × Axis) (h : g.image) :
    MeasurePreserving (translate e h)
      (Measure.pi (fun _ : Site l × Axis => haar)) (Measure.pi (fun _ : Site l × Axis => haar)) := by
  have := image_sc g
  exact measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ => haar)
    (fun k => measurePreserving_mul_left haar (if k=e then h else 1))

private theorem integral_comparison {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w f : X → ℝ≥0∞) {T : X → X} (hm : MeasurePreserving T μ μ)
    (hw : Measurable w) (hf : Measurable f) (K : ℝ≥0∞)
    (first : ∀ x, w x ≤ K * w (T x)) (second : ∀ x, w (T x) ≤ K * w x) :
    (∫⁻ x, f (T x) ∂μ.withDensity w) ≤ K * (∫⁻ x, f x ∂μ.withDensity w) ∧
    (∫⁻ x, f x ∂μ.withDensity w) ≤ K * (∫⁻ x, f (T x) ∂μ.withDensity w) := by
  have c1 : (∫⁻ x, f (T x) ∂μ.withDensity w) = ∫⁻ x, w x * f (T x) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hw (g := fun x => f (T x)) (hf.comp hm.measurable)
  have c2 : (∫⁻ x, f x ∂μ.withDensity w) = ∫⁻ x, w x * f x ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hw hf
  rw [c1,c2]
  have transport := hm.lintegral_comp (hw.mul hf)
  change (∫⁻ x, w (T x) * f (T x) ∂μ) = ∫⁻ x, w x * f x ∂μ at transport
  change (∫⁻ x, w x * f (T x) ∂μ) ≤ K * (∫⁻ x, w x * f x ∂μ) ∧
    (∫⁻ x, w x * f x ∂μ) ≤ K * (∫⁻ x, w x * f (T x) ∂μ)
  have m1 : Measurable (fun x => w (T x) * f (T x)) := (hw.comp hm.measurable).mul (hf.comp hm.measurable)
  have m2 : Measurable (fun x => w x * f (T x)) := hw.mul (hf.comp hm.measurable)
  constructor
  · rw [← transport, ← lintegral_const_mul K m1]
    exact lintegral_mono fun x => (mul_le_mul_right' (first x) _).trans_eq (mul_assoc _ _ _)
  · rw [← transport, ← lintegral_const_mul K m2]
    exact lintegral_mono fun x => (mul_le_mul_right' (second x) _).trans_eq (mul_assoc _ _ _)

theorem law_translate_comparison {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (e : Site l × Axis)
    (h : g.image) (f : Configuration g l → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f (translate e h U) ∂wilsonLaw g l β haar) ≤
        ENNReal.ofReal (Real.exp (12*|β|)) * (∫⁻ U, f U ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, f U ∂wilsonLaw g l β haar) ≤
        ENNReal.ofReal (Real.exp (12*|β|)) * (∫⁻ U, f (translate e h U) ∂wilsonLaw g l β haar) := by
  have := image_sc g
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂μ
  have hz : 0 < Z := WilsonNormalization.partition_pos β μ
  let w := fun U : Configuration g l => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)
  let K := Real.exp (12*|β|)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul WilsonNormalization.energy_continuous)).div_const Z).measurable
  have pair (U V : Configuration g l) (hag : ∀ k, k ≠ e → U k = V k) :
      w U ≤ ENNReal.ofReal K * w V := by
    have hb := boltzmann_local_comparison β e U V hag
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    change Real.exp _ / Z ≤ K * (Real.exp _ / Z)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb hz.le
  apply integral_comparison μ w f (prior_translate haar e h) hw hf
  · intro U
    apply pair
    intro k hk
    simp only [translate,if_neg hk,one_mul]
  · intro U
    apply pair
    intro k hk
    simp only [translate,if_neg hk,one_mul]

end W9061591.WilsonLocalEnergy
