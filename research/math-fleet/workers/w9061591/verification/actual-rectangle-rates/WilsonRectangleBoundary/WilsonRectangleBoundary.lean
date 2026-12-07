import WilsonStripBoundary

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory
open scoped BigOperators

theorem rectangle_action_pathwise {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (w h : ℕ) (U : Configuration g l) :
    action (rectangle x d w h U) ≤ (h:ℝ)*∑ j : Fin h, action (stripBoundary (stripSite x d.val.2 j.val) d w U) := by
  rw [rectangle_stack]
  exact (action_word h _).trans_eq (by simp only [action_oriented])

theorem rectangle_action_mean {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (w h : ℕ) :
    (∫ U, action (rectangle x d w h U) ∂wilsonLaw g l β haar) ≤
      6*((w:ℝ)*(h:ℝ))^2*averageAction l β haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let base := fun j => stripSite x d.val.2 j
  have cb (j k : ℕ) : Continuous fun U : Configuration g l => «prefix» (stripBottom (base j) d U) k :=
    prefix_continuous (fun (U : Configuration g l) => stripBottom (base j) d U) (fun n => continuous_apply _) k
  have ct (j k : ℕ) : Continuous fun U : Configuration g l => «prefix» (stripTop (base j) d U) k :=
    prefix_continuous (fun (U : Configuration g l) => stripTop (base j) d U) (fun n => continuous_apply _) k
  have cside (j k : ℕ) : Continuous fun U : Configuration g l => stripSide (base j) d U k := continuous_apply _
  have cs (j : ℕ) : Continuous fun U : Configuration g l => stripBoundary (base j) d w U :=
    (((cb j w).mul (cside j w)).mul (ct j w).inv).mul (cside j 0).inv
  have istrip (j : Fin h) : Integrable (fun U => action (stripBoundary (base j.val) d w U)) μ :=
    ((action_continuous g).comp (cs j.val)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have right : Continuous (fun U : Configuration g l => «prefix» (fun j => stripSide (base j) d U w) h) :=
    prefix_continuous _ (fun j => cside j w) _
  have left : Continuous (fun U : Configuration g l => «prefix» (fun j => stripSide (base j) d U 0) h) :=
    prefix_continuous _ (fun j => cside j 0) _
  have cr : Continuous (rectangle x d w h) := (((cb 0 w).mul right).mul (cb h w).inv).mul left.inv
  have ir : Integrable (fun U => action (rectangle x d w h U)) μ :=
    ((action_continuous g).comp cr).integrable_of_hasCompactSupport isClosed_closure.isCompact
  calc
    _ ≤ ∫ U, (h:ℝ) * ∑ j : Fin h, action (stripBoundary (base j.val) d w U) ∂μ :=
      integral_mono ir ((integrable_finsetSum _ fun j _ => istrip j).const_mul _)
        (rectangle_action_pathwise x d w h)
    _ = (h:ℝ)*∑ j : Fin h, ∫ U, action (stripBoundary (base j.val) d w U) ∂μ := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => istrip j)]
    _ ≤ (h:ℝ)*∑ _ : Fin h, 6*(w:ℝ)^2*averageAction l β haar :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => strip_boundary_action haar β l (base j.val) d w) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem rectangle_frobenius_moment {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (w h : ℕ) :
    (∫ U, length (rectangle x d w h U)^2 ∂wilsonLaw g l β haar) ≤
      12*((g.n+1:ℕ):ℝ)*(((w:ℝ)*(h:ℝ))^2*averageAction l β haar) := by
  simp_rw [length_sq]
  rw [integral_const_mul]
  calc
    _ ≤ (2*((g.n+1:ℕ):ℝ))*(6*((w:ℝ)*(h:ℝ))^2*averageAction l β haar) :=
      mul_le_mul_of_nonneg_left (rectangle_action_mean haar β l x d w h) (by positivity)
    _ = _ := by ring

theorem rectangle_mean_square_vanishes {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℕ → ℝ) (l : ℕ → ℕ+) (x : (n : ℕ) → Site (l n)) (d : ℕ → Directions)
    (w h : ℕ → ℕ)
    (budget : Filter.Tendsto (fun n => ((w n:ℝ)*(h n:ℝ))^2*averageAction (l n) (β n) haar)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ U, length (rectangle (x n) (d n) (w n) (h n) U)^2
      ∂wilsonLaw g (l n) (β n) haar) Filter.atTop (nhds 0) := by
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => rectangle_frobenius_moment haar (β n) (l n) (x n) (d n) (w n) (h n))
    (by simpa only [mul_zero] using budget.const_mul (12*((g.n+1:ℕ):ℝ)))

end W9061591.WilsonOrdered
end
