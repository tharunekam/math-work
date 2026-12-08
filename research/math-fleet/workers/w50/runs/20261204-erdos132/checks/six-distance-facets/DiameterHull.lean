import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.StrictConvexSpace

namespace Erdos132.DiameterHull

open Metric

/-- A farthest point of a strictly convex normed space is outside the convex hull
of all other sites in the same closed ball. The original set need not be finite. -/
theorem farthest_not_in_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {S : Set E} {p q : E}
    (outside : q∉S) (farthest : ∀ x∈S,dist x p≤dist q p) :
    q∉convexHull ℝ S := by
  let T : Set E := {x | x∈closedBall p (dist q p) ∧ x≠q}
  have convex : Convex ℝ T := by
    apply convex_iff_pairwise_pos.mpr
    intro x hx y hy xy a b ha hb hab
    have interior := combo_mem_ball_of_ne hx.1 hy.1 xy ha hb hab
    refine ⟨ball_subset_closedBall interior,?_⟩
    intro eq
    have strict : dist (a • x+b • y) p < dist q p := interior
    rw [eq] at strict
    exact (lt_irrefl _ strict)
  have within : S⊆T := fun x hx => ⟨farthest x hx,fun eq => outside (eq ▸ hx)⟩
  intro member
  exact (convexHull_min within convex member).2 rfl

end Erdos132.DiameterHull
#print axioms Erdos132.DiameterHull.farthest_not_in_hull
