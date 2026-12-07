import WilsonSurfaceWord
import WilsonPathAlgebra

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory
open scoped BigOperators

theorem strip_boundary_action {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (m : ℕ) :
    (∫ U, action (stripBoundary x d m U) ∂wilsonLaw g l β haar) ≤
      6*(m:ℝ)^2*averageAction l β haar := by
  let path := fun i : Fin m => fun U : Configuration g l => stripTransport (stripTop x d U) (stripSide x d U) i.val
  have top_c (k : ℕ) : Continuous (fun U : Configuration g l => «prefix» (stripTop x d U) k) := by
    induction k with
    | zero => exact continuous_const
    | succ k h => exact h.mul (continuous_apply _)
  have cont (i : Fin m) : Continuous (path i) :=
    ((continuous_apply _).mul (top_c i.val)).mul (continuous_apply _).inv
  have eq (U : Configuration g l) :
      stripBoundary x d m U = surfaceWord (fun i : Fin m => stripSite x d.val.1 i.val)
        (fun _ => d) (fun _ => false) path U :=
    strip_stokes (stripBottom x d U) (stripTop x d U) (stripSide x d U) m
  simpa only [← eq] using mean_surface_action haar β l (fun i : Fin m => stripSite x d.val.1 i.val)
    (fun _ => d) (fun _ => false) path cont

end W9061591.WilsonOrdered
end
