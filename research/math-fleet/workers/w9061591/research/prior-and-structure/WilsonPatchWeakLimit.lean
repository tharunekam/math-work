import WilsonJointPlaquette
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
namespace W9061591.WilsonFreeEnergy
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

private theorem image_second_countable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

def patchMap {g : GaugeGroup} {l : ℕ+} {m : ℕ} (x : Fin m → Site l) (d : Fin m → Directions)
    (U : Configuration g l) : Fin m → g.image := fun i => plaquette U (x i) (d i).val.1 (d i).val.2

private theorem patch_measurable {g : GaugeGroup} {l : ℕ+} {m : ℕ}
    (x : Fin m → Site l) (d : Fin m → Directions) : Measurable (patchMap (g := g) x d) := by
  have := image_second_countable g
  have hc : Continuous (patchMap (g := g) x d) := by
    apply continuous_pi
    intro i
    dsimp [patchMap,plaquette]
    fun_prop
  exact hc.measurable

def patchLaw {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    {m : ℕ} (β : ℝ) (l : ℕ+) (x : Fin m → Site l) (d : Fin m → Directions) :
    ProbabilityMeasure (Fin m → g.image) :=
  (⟨wilsonLaw g l β haar, WilsonNormalization.law_probability β haar⟩ :
    ProbabilityMeasure (Configuration g l)).map (patch_measurable x d).aemeasurable

theorem weak_dirac_of_concentration {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (a : X) (ν : ℕ → ProbabilityMeasure X)
    (concentrates : ∀ O : Set X, IsOpen O → a ∈ O → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, (ν n : Measure X).real Oᶜ < δ) :
    Tendsto ν atTop (𝓝 (⟨Measure.dirac a,inferInstance⟩ : ProbabilityMeasure X)) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F closedF
  change _ ≤ (Measure.dirac a).real F
  by_cases contains : a ∈ F
  · rw [measureReal_def,Measure.dirac_apply' _ closedF.measurableSet,indicator_of_mem contains]
    change _ ≤ (1:ℝ)
    apply Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => measureReal_nonneg))
    apply Eventually.of_forall
    intro n
    simpa only [probReal_univ] using (measureReal_mono (μ := (ν n : Measure X)) (subset_univ F))
  · have limit : Tendsto (fun n => (ν n : Measure X).real F) atTop (𝓝 (0:ℝ)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ pos
      have key := concentrates Fᶜ closedF.isOpen_compl contains δ pos
      simpa only [compl_compl,Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg] using key
    rw [limit.limsup_eq,measureReal_def,Measure.dirac_apply' _ closedF.measurableSet,indicator_of_notMem contains]
    simp

theorem patch_law_weak_limit (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {m : ℕ}
    (β : ℕ → ℝ) (run : Tendsto β atTop atTop) (l : ℕ → ℕ+)
    (x : (n : ℕ) → Fin m → Site (l n)) (d : ℕ → Fin m → Directions) :
    Tendsto (fun n => patchLaw haar (β n) (l n) (x n) (d n)) atTop
      (𝓝 (⟨Measure.dirac (fun _ => (1 : g.image)),inferInstance⟩ : ProbabilityMeasure (Fin m → g.image))) := by
  have := image_second_countable g
  apply weak_dirac_of_concentration
  intro O openO oneO δ pos
  obtain ⟨B,cut⟩ := joint_plaquette_flatness g haar openO oneO pos
  filter_upwards [run.eventually (eventually_ge_atTop B)] with n hn
  change ((wilsonLaw g (l n) (β n) haar).map (patchMap (x n) (d n))).real Oᶜ < δ
  rw [map_measureReal_apply (patch_measurable _ _) openO.measurableSet.compl]
  exact cut (β n) hn (l n) (x n) (d n)

end W9061591.WilsonFreeEnergy
end
