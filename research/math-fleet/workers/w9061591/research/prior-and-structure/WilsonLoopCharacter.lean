import WilsonRectangleBoundary
import WilsonLoopTransport
import WilsonComplexCharacter

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy WilsonCharacter MeasureTheory Filter
open scoped Topology

theorem forward_continuous {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Axis) (k : ℕ) :
    Continuous (@forward g l x d k) :=
  prefix_continuous (fun (U : Configuration g l) (j : ℕ) => U (stripSite x d j,d)) (fun j => continuous_apply (stripSite x d j,d)) k

theorem rectangle_continuous {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions) (w h : ℕ) :
    Continuous (@rectangle g l x d w h) := by
  change Continuous (fun U : Configuration g l => rectangle x d w h U)
  simp_rw [rectangle_sides]
  exact (((forward_continuous x d.val.1 w).mul (forward_continuous _ d.val.2 h)).mul
    (forward_continuous _ d.val.1 w).inv).mul (forward_continuous x d.val.2 h).inv

/-- The second moment of the complex Wilson character has no dimension factor. -/
theorem rectangle_character_moment {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (w h : ℕ) :
    (∫ U, ‖normalized (rectangle x d w h U)-1‖^2 ∂wilsonLaw g l β haar) ≤
      12*((w:ℝ)*(h:ℝ))^2*averageAction l β haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  have c : Continuous (@rectangle g l x d w h) := rectangle_continuous x d w h
  have obs : Continuous (fun U : Configuration g l => ‖normalized (rectangle x d w h U)-1‖^2) :=
    (((normalized_continuous g).comp c).sub continuous_const).norm.pow 2
  have ai : Integrable (fun U => action (rectangle x d w h U)) μ :=
    ((action_continuous g).comp c).integrable_of_hasCompactSupport isClosed_closure.isCompact
  calc
    _ ≤ ∫ U, 2*action (rectangle x d w h U) ∂μ :=
      integral_mono (obs.integrable_of_hasCompactSupport isClosed_closure.isCompact)
        (ai.const_mul _) (fun U => normalized_control _)
    _ = 2*(∫ U, action (rectangle x d w h U) ∂μ) := integral_const_mul _ _
    _ ≤ 2*(6*((w:ℝ)*(h:ℝ))^2*averageAction l β haar) :=
      mul_le_mul_of_nonneg_left (rectangle_action_mean haar β l x d w h) (by norm_num)
    _ = _ := by ring

theorem rectangle_character_vanishes {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℕ → ℝ) (l : ℕ → ℕ+) (x : (n : ℕ) → Site (l n)) (d : ℕ → Directions) (w h : ℕ → ℕ)
    (budget : Tendsto (fun n => ((w n : ℝ)*(h n : ℝ))^2*averageAction (l n) (β n) haar) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, ‖normalized (rectangle (x n) (d n) (w n) (h n) U)-1‖^2
      ∂wilsonLaw g (l n) (β n) haar) atTop (𝓝 0) := by
  have cap (n : ℕ) := rectangle_character_moment haar (β n) (l n) (x n) (d n) (w n) (h n)
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) cap
    (by simpa only [mul_assoc, mul_zero] using budget.const_mul 12)

end W9061591.WilsonOrdered
end
