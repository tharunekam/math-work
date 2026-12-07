import WilsonGaugeCovariance
import WilsonNormalization
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Gauge invariance of the normalized finite Wilson law

The product of the registered left Haar probabilities is already invariant
under independent left and right link multiplications. The right-invariance
argument below follows from the two-coordinate shear identities in Mathlib
and does not require an additional compact-space instance on the matrix group.
-/

namespace W9061591.WilsonGauge

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped ENNReal

/-- Inversion preserves any left-invariant probability on a measurable group. -/
theorem probability_inversion {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    MeasurePreserving (Inv.inv : G → G) μ μ := by
  have hf : MeasurePreserving (Prod.fst : G × G → G) (μ.prod μ) μ := measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : G × G → G) (μ.prod μ) μ := measurePreserving_snd
  have hi : MeasurePreserving (fun z : G × G => z.1⁻¹) (μ.prod μ) μ :=
    hs.comp (measurePreserving_mul_prod_inv μ μ)
  refine ⟨measurable_inv, ?_⟩
  calc
    _ = Measure.map (Inv.inv : G → G) (Measure.map Prod.fst (μ.prod μ)) :=
      congrArg (Measure.map (Inv.inv : G → G)) hf.map_eq.symm
    _ = Measure.map ((Inv.inv : G → G) ∘ Prod.fst) (μ.prod μ) := Measure.map_map measurable_inv measurable_fst
    _ = μ := hi.map_eq

theorem probability_mul_right {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (b : G) :
    MeasurePreserving (fun x => x*b) μ μ := by
  have hi := probability_inversion μ
  simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
    hi.comp ((measurePreserving_mul_left μ b⁻¹).comp hi)

private theorem secondCountable_image (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

set_option maxHeartbeats 1200000 in
theorem prior_transform {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (t : Site l → g.image) :
    MeasurePreserving (transform t)
      (Measure.pi (fun _ : Site l × Axis => haar)) (Measure.pi (fun _ : Site l × Axis => haar)) := by
  have := secondCountable_image g
  let link (e : Site l × Axis) (u : g.image) := t e.1 * u * (t (e.1 + Pi.single e.2 1))⁻¹
  have each (e : Site l × Axis) : MeasurePreserving (link e) haar haar :=
    (probability_mul_right haar _).comp (measurePreserving_mul_left haar _)
  exact measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ => haar) each

private theorem preserve_invariant_density {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → X} (h : MeasurePreserving f μ μ)
    (w : X → ℝ≥0∞) (hw : Measurable w) (same : ∀ x, w (f x) = w x) :
    MeasurePreserving f (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨h.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in f ⁻¹' s, w (f x) ∂μ := by simp only [same]
    _ = ∫⁻ y in s, w y ∂Measure.map f μ := (setLIntegral_map hs hw h.measurable).symm
    _ = _ := by rw [h.map_eq]

/-- Every fixed periodic site gauge transformation preserves the exact
normalized Wilson probability measure at any real coupling. -/
theorem law_transform {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (t : Site l → g.image) :
    MeasurePreserving (transform t) (wilsonLaw g l β haar) (wilsonLaw g l β haar) := by
  have := secondCountable_image g
  unfold wilsonLaw
  apply preserve_invariant_density (prior_transform haar t)
  · apply ENNReal.measurable_ofReal.comp
    exact ((Real.continuous_exp.comp (continuous_const.mul WilsonNormalization.energy_continuous)).div_const _).measurable
  · intro U
    simp only [wilsonEnergy_transform]

theorem family_law_transform {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (t : Site (C.period p * C.denominator N) → g.image) :
    MeasurePreserving (transform t)
      (wilsonLaw g _ (C.beta N p) C.haar) (wilsonLaw g _ (C.beta N p) C.haar) := by
  have := C.probability
  have := C.invariantHaar
  exact law_transform (C.beta N p) C.haar t

end W9061591.WilsonGauge
