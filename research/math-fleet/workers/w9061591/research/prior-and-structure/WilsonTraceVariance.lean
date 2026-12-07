import WilsonPlaquetteVariance
import WilsonHolonomy
import WilsonRigidity

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory

noncomputable def traceReal {g : GaugeGroup} (a : g.image) : ℝ := a.val.val.trace.re

theorem traceReal_continuous (g : GaugeGroup) : Continuous (@traceReal g) :=
  Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)

theorem traceReal_variance_pos (g : GaugeGroup) (simple : g.IsSimple)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] :
    0 < variance (@traceReal g) haar := by
  obtain ⟨u,hu⟩ := WilsonConstruction.nontrivial_image_of_simple g simple
  apply variance_haar_pos haar traceReal (traceReal_continuous g) (a := u) (b := 1)
  intro h
  apply hu
  apply (WilsonRigidity.re_trace_eq_dimension_iff u).mp
  calc
    _ = traceReal (1 : g.image) := h
    _ = _ := by change (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re = _; simp

theorem traceReal_uniform_variance (g : GaugeGroup) (simple : g.IsSimple) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ v : ℝ, 0 < v ∧ ∀ (l : ℕ+) (_ : 1 < l.val) (x : Site l) (i j : Axis) (_ : i ≠ j),
      v ≤ variance (fun U : Configuration g l => traceReal (plaquette U x i j)) (wilsonLaw g l β haar) := by
  let K := Real.exp (12*|β|)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨variance (@traceReal g) haar/K, div_pos (traceReal_variance_pos g simple haar) hK, ?_⟩
  intro l large x i j distinct
  apply (div_le_iff₀ hK).mpr
  exact (variance_comparison large β haar x i j distinct traceReal
    (traceReal_continuous g)).trans_eq (mul_comm _ _)

end W9061591.WilsonLocalEnergy
