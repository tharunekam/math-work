import WilsonRectangleTranslation
import WilsonEquivariantLaw

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonLocalEnergy MeasureTheory Set
open scoped ENNReal

theorem rectangle_marginal_bounds {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar] (x : Site l) (d : Directions)
    (w h : ℕ) (wp : 0 < w) (wle : w ≤ l.val) (hp : 0 < h) (hlt : h < l.val)
    (f : g.image → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂haar) ≤ ENNReal.ofReal (Real.exp (12*|β|)) *
      (∫⁻ U, f (rectangle x d w h U) ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, f (rectangle x d w h U) ∂wilsonLaw g l β haar) ≤
      ENNReal.ofReal (Real.exp (12*|β|)) * (∫⁻ a, f a ∂haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  refine equivariant_marginal_bounds β haar (x,d.val.1) (rectangle x d w h) ?_
    (rectangle_translate x d w h wp wle hp hlt) f hf
  have c (z : Site l) (i : Axis) (k : ℕ) : Continuous (@forward g l z i k) :=
    prefix_continuous (fun (U : Configuration g l) (j : ℕ) => U (stripSite z i j,i)) (fun j => continuous_apply (stripSite z i j,i)) k
  apply Continuous.measurable
  change Continuous (fun U : Configuration g l => rectangle x d w h U)
  simp_rw [rectangle_sides]
  simpa only [Pi.mul_def,Pi.inv_def] using (((c x d.val.1 w).mul (c _ d.val.2 h)).mul (c _ d.val.1 w).inv).mul (c x d.val.2 h).inv

end W9061591.WilsonOrdered
end
