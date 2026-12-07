import WilsonRunningFlatness
import WilsonPlaquetteObservable

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonFreeEnergy MeasureTheory Filter
open scoped BigOperators Topology

noncomputable def bareAction (g : GaugeGroup) (d : Directions) : LocalObservable g where
  value N p x U := ((action (plaquette U x d.val.1 d.val.2) : ℝ) : ℂ)
  continuous N p x := by
    apply Complex.continuous_ofReal.comp ((action_continuous g).comp ?_)
    unfold plaquette
    fun_prop
  invariant N p x t U := by
    unfold action
    rw [WilsonGauge.plaquette_transform,WilsonGauge.trace_conjugate]
  localSupport := by
    refine ⟨corners d.val.1 d.val.2,?_⟩
    intro N p x
    dsimp only
    intro U V same
    rw [plaquette_from_corners x d.val.1 d.val.2 U V same]

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

theorem finite_bare_action_bound {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {n : ℕ} (d : Fin (n+1) → Directions) (x : Fin (n+1) → Site l) :
    ‖∫ U : Configuration g l, ∏ i, ((action (plaquette U (x i) (d i).val.1 (d i).val.2) : ℝ) : ℂ)
      ∂wilsonLaw g l β haar‖ ≤ (2:ℝ)^n*6*averageAction l β haar := by
  have := image_sc g
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let f := fun i (U : Configuration g l) => action (plaquette U (x i) (d i).val.1 (d i).val.2)
  have each (i) (U) : 0 ≤ f i U ∧ f i U ≤ 2 := WilsonNormalization.action_term_bounds _
  have cf : Continuous (f 0) := by
    apply (action_continuous g).comp
    dsimp [plaquette]
    fun_prop
  have hf : Integrable (f 0) μ := cf.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have bound (U : Configuration g l) :
      ‖∏ i, (f i U : ℂ)‖ ≤ (2:ℝ)^n * f 0 U := by
    rw [Finset.norm_prod,Fin.prod_univ_succ,mul_comm]
    have rest : (∏ i : Fin n, ‖(f i.succ U : ℂ)‖) ≤ ∏ _i : Fin n, (2:ℝ) := by
      apply Finset.prod_le_prod
      · intro i _
        exact norm_nonneg _
      · intro i _
        simpa [Real.norm_eq_abs,abs_of_nonneg (each i.succ U).1] using (each i.succ U).2
    have h0 : ‖(f 0 U : ℂ)‖ = f 0 U := by simp [Real.norm_eq_abs,abs_of_nonneg (each 0 U).1]
    rw [h0]
    exact mul_le_mul_of_nonneg_right (by simpa using rest) (each 0 U).1
  calc
    ‖∫ U, ∏ i, (f i U : ℂ) ∂μ‖ ≤ ∫ U, (2:ℝ)^n*f 0 U ∂μ :=
      norm_integral_le_of_norm_le (hf.const_mul _) (Eventually.of_forall bound)
    _ = (2:ℝ)^n*(∫ U, f 0 U ∂μ) := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (plaquette_action_bound β haar (x 0) (d 0)) (by positivity)
end W9061591.WilsonUV
