import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! A uniform first-order Taylor remainder on a compact convex set. Two
applications of the convex mean value inequality suffice for a vector-valued
map. The target need not be finite-dimensional. -/

namespace W863QuadraticRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a compact convex set a C² map has a uniform quadratic remainder. -/
theorem compact_convex (r : E → F) (hr : ContDiff ℝ 2 r)
    {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have first : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by decide)
  have second : Continuous (fun z => ‖fderiv ℝ (fderiv ℝ r) z‖) :=
    (first.continuous_fderiv one_ne_zero).norm
  obtain ⟨b, hb⟩ := compact.bddAbove_image second.continuousOn
  let C : ℝ := max 1 b
  have pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (z : E) (hz : z ∈ K) : ‖fderiv ℝ (fderiv ℝ r) z‖ ≤ C :=
    (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  refine ⟨C, pos, ?_⟩
  intro x hx y hy
  let D := K ∩ Metric.closedBall x ‖y - x‖
  have convexD : Convex ℝ D := convex.inter (convex_closedBall x _)
  have xD : x ∈ D := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have yD : y ∈ D := ⟨hy, Metric.mem_closedBall.mpr (by simp only [dist_eq_norm, le_refl])⟩
  have oscillation (z : E) (hz : z ∈ D) :
      ‖fderiv ℝ r z - fderiv ℝ r x‖ ≤ C * ‖y - x‖ := by
    have hz' : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hz.2)
    exact (convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => first.differentiable one_ne_zero w) bound hx hz.1).trans
        (mul_le_mul_of_nonneg_left hz' pos.le)
  calc
    ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ (C * ‖y - x‖) * ‖y - x‖ :=
      convexD.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
        (fun z _ => hr.differentiable (by decide) z) oscillation xD yD
    _ = C * ‖y - x‖ ^ 2 := by rw [pow_two, mul_assoc]

/-- The constant depends only on the map and the fixed closed ball. -/
theorem closedBall [FiniteDimensional ℝ E] (r : E → F) (hr : ContDiff ℝ 2 r)
    (center : E) (radius : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall center radius,
      ∀ y ∈ Metric.closedBall center radius,
        ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ C * ‖y - x‖ ^ 2 :=
  compact_convex r hr (isCompact_closedBall center radius) (convex_closedBall center radius)

end W863QuadraticRemainder
