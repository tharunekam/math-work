import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith

namespace DurerFleet

open InnerProductGeometry

/-- The three face angles meeting at a tetrahedral vertex have total at most
a full turn. The inequality also holds for degenerate triples of rays. -/
theorem three_ray_perimeter {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y z : V) : angle x y + angle y z + angle z x ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle x (-z) y
  rw [angle_neg_right, angle_neg_left, angle_comm x z, angle_comm z y] at h
  linarith

end DurerFleet
