import WilsonSeparatedIndependence
import WilsonTraceVariance

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory

/-- Both plaquette traces fluctuate at zero coupling although their separated covariance vanishes. -/
theorem positive_variances_zero_covariance (g : GaugeGroup) (simple : g.IsSimple) {l : ℕ+}
    (large : 1 < l.val) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k) :
    let μ := wilsonLaw g l 0 haar
    let X := fun U => traceReal (plaquette U x i j)
    let Y := fun U => traceReal (plaquette U y i j)
    0 < variance X μ ∧ 0 < variance Y μ ∧ covariance X Y μ = 0 := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  have : IsProbabilityMeasure (wilsonLaw g l 0 haar) := WilsonNormalization.law_probability 0 haar
  obtain ⟨v,pos,lower⟩ := traceReal_uniform_variance g simple 0 haar
  have sq (z : Site l) : MemLp (fun U => traceReal (plaquette U z i j)) 2 (wilsonLaw g l 0 haar) := by
    have c : Continuous (fun U : Configuration g l => plaquette U z i j) := by
      dsimp only [plaquette]
      fun_prop
    exact ((traceReal_continuous g).comp c).memLp_of_hasCompactSupport isClosed_closure.isCompact
  exact ⟨pos.trans_le (lower l large x i j distinct),pos.trans_le (lower l large y i j distinct),
    separated_plaquette_covariance_zero large haar x y i j k distinct other away traceReal traceReal
      (traceReal_continuous g).measurable (traceReal_continuous g).measurable (sq x) (sq y)⟩

end W9061591.WilsonLocalEnergy
end
