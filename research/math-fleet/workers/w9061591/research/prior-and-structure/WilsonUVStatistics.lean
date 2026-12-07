import WilsonStandardizedTrace

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonLocalEnergy MeasureTheory ProbabilityTheory

private theorem image_sc (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

noncomputable abbrev law (g : GaugeGroup) (s : ℝ) (haar : Measure g.image) (N p : ℕ) :=
  wilsonLaw g (latticeSize N p) (s*Real.log ((scale N).val : ℝ)) haar

noncomputable def centeredValue (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    (i j : Axis) (N p : ℕ) (x : Site (latticeSize N p)) (U : Configuration g (latticeSize N p)) : ℝ :=
  ((standardizedTrace g s haar i j).value N p x U).re

theorem normalized_statistics (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 ≤ s)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (i j : Axis) (different : i ≠ j) (N p : ℕ) (x : Site (latticeSize N p)) :
    let z := centeredValue g s haar i j N p x
    let μ := law g s haar N p
    (∫ U, z U ∂μ) = 0 ∧ (∫ U, (z U)^2 ∂μ) = 1 ∧ ∀ U,
      variance (@traceReal g) haar * (z U)^2 ≤
        (2*((g.n+1 : ℕ) : ℝ))^2 * ((scale N).val : ℝ) ^ (12*s) := by
  have := WilsonHaar.compact_image g
  have := image_sc g
  let β := s*Real.log ((scale N).val : ℝ)
  let μ := law g s haar N p
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let f : Configuration g (latticeSize N p) → ℝ := fun U => traceReal (plaquette U x i j)
  let v := variance (@traceReal g) haar
  have large : 1 < (latticeSize N p).val := by change 1 < (p+2)*(N+2); nlinarith
  have v0 : 0 < v := traceReal_variance_pos g hg haar
  have comp : v ≤ Real.exp (12*|β|)*variance f μ :=
    variance_comparison large β haar x i j different traceReal (traceReal_continuous g)
  have var_pos : 0 < variance f μ := by
    by_contra! nonpos
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (12*|β|)).le nonpos
    linarith
  have cf : Continuous f := Complex.continuous_re.comp ((plaquetteTrace g i j).continuous N p x)
  have hf : Integrable f μ := cf.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have size : 1 ≤ ((scale N).val : ℝ) := by exact_mod_cast (show 1 ≤ N+2 by omega)
  have exponential : Real.exp (12*|β|) = ((scale N).val : ℝ)^(12*s) := by
    rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one size),abs_of_nonneg (mul_nonneg hs (Real.log_nonneg size))]
    unfold β
    congr 1
    ring
  change (∫ U, standard μ f U ∂μ) = 0 ∧ (∫ U, (standard μ f U)^2 ∂μ) = 1 ∧ _
  refine ⟨standard_first hf,standard_second hf.aestronglyMeasurable var_pos,?_⟩
  intro U
  rw [← exponential]
  exact standard_square_bound var_pos (Real.exp_pos _).le comp (by positivity)
    (fun W => WilsonNormalization.abs_re_trace_le (plaquette W x i j)) U

end W9061591.WilsonUV
