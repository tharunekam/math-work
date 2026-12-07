import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform finite-volume Wilson action bounds and probability normalization

Unitarity gives a pointwise estimate on every plaquette trace. The resulting
domination works for arbitrary real coupling, without a sign assumption or
a separate compact-space hypothesis on the configuration group.
-/

namespace W9061591.WilsonNormalization

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : ℕ+}

theorem abs_re_trace_le (a : g.image) :
    |a.val.val.trace.re| ≤ ((g.n + 1 : ℕ) : ℝ) := by
  calc
    |a.val.val.trace.re| ≤ ‖a.val.val.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖a.val.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (g.n + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary a.val.property i i
    _ = ((g.n + 1 : ℕ) : ℝ) := by simp

theorem action_term_bounds (a : g.image) :
    0 ≤ 1 - a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) ∧
    1 - a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) ≤ 2 := by
  have hp : 0 < ((g.n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_re_trace_le a)
  have ht : a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    simpa using hu
  have hb : -1 ≤ a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hp).mpr
    simpa using hl
  exact ⟨by linarith, by linarith⟩

theorem energy_bounds (U : Configuration g l) :
    0 ≤ wilsonEnergy U ∧ wilsonEnergy U ≤ 2 * (Fintype.card (Site l × Directions) : ℝ) := by
  unfold wilsonEnergy
  constructor
  · exact Finset.sum_nonneg fun _ _ => (action_term_bounds _).1
  · calc
      _ ≤ ∑ _ : Site l × Directions, (2 : ℝ) :=
        Finset.sum_le_sum fun _ _ => (action_term_bounds _).2
      _ = _ := by simp [mul_comm]

theorem energy_continuous : Continuous (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  have ha : Continuous (fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  exact continuous_const.sub <|
    (Complex.continuous_re.comp ((continuous_subtype_val.comp
      (continuous_subtype_val.comp ha)).matrix_trace)).div_const _

theorem boltzmann_integrable (β : ℝ) (μ : Measure (Configuration g l)) [IsFiniteMeasure μ] :
    Integrable (fun U => Real.exp (-β * wilsonEnergy U)) μ := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  apply Integrable.of_mem_Icc 0 (Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ))))
  · exact (Real.continuous_exp.comp (continuous_const.mul energy_continuous)).measurable.aemeasurable
  · filter_upwards with U
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    calc
      -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
      _ = |β| * wilsonEnergy U := by rw [abs_mul, abs_neg, abs_of_nonneg (energy_bounds U).1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (energy_bounds U).2 (abs_nonneg β)

theorem partition_pos (β : ℝ) (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ] :
    0 < ∫ U, Real.exp (-β * wilsonEnergy U) ∂μ :=
  integral_exp_pos (boltzmann_integrable β μ)

theorem law_probability (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonLaw g l β haar) := by
  let prior : Measure (Configuration g l) := Measure.pi (fun _ => haar)
  let w : Configuration g l → ℝ := fun U => Real.exp (-β * wilsonEnergy U)
  let Z := ∫ U, w U ∂prior
  have hz : 0 < Z := partition_pos β prior
  have hi : Integrable w prior := boltzmann_integrable β prior
  constructor
  change prior.withDensity (fun U => ENNReal.ofReal (w U / Z)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
      (Filter.Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le hz.le),
    integral_div]
  exact ENNReal.ofReal_eq_one.mpr (div_self hz.ne')

end W9061591.WilsonNormalization
