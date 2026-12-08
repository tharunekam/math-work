import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace Erdos132.RankOneCrossing
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A proper crossing of the two diagonals gives the strict opposite-side inequality. -/
theorem cross_sum {a b c e z : Plane} (ac : Wbtw ℝ a z c) (be : Wbtw ℝ b z e)
    (proper : ¬ Wbtw ℝ a z b) :
    dist a b + dist c e < dist a c + dist b e := by
  have strict := dist_lt_dist_add_dist_iff.mpr proper
  have triangle := dist_triangle c z e
  rw [dist_comm z b] at strict
  rw [dist_comm c z] at triangle
  linarith only [strict, triangle, dist_add_dist_eq_iff.mpr ac, dist_add_dist_eq_iff.mpr be]

/-- In a rank-one distance graph, a blue side opposite a red side forces both
diagonals of a properly crossing quadrilateral to be red. -/
theorem red_diagonals (S : Finset Plane) {a b c e z : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (ac : Wbtw ℝ a z c) (be : Wbtw ℝ b z e) (proper : ¬ Wbtw ℝ a z b)
    (lt : dist a b < dist c e)
    (rank : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (dist a b < ·)).card ≤ 1) :
    dist a c = dist c e ∧ dist b e = dist c e := by
  classical
  let D := (S.offDiag.image (fun p => dist p.1 p.2)).filter (dist a b < ·)
  have mem {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (h : dist a b < dist x y) :
      dist x y ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr
      ⟨hx, hy, dist_pos.mp (lt_of_le_of_lt dist_nonneg h)⟩, rfl⟩, h⟩
  have red {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (h : dist a b < dist x y) :
      dist x y = dist c e := Finset.card_le_one.mp rank _ (mem hx hy h) _ (mem hc he lt)
  have bound {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ dist c e := by
    by_cases h : dist a b < dist x y
    · exact (red hx hy h).le
    · exact (le_of_not_gt h).trans lt.le
  have sum := cross_sum ac be proper
  exact ⟨red ha hc (by linarith only [sum, bound hb he]),
    red hb he (by linarith only [sum, bound ha hc])⟩

theorem forbidden_N (S : Finset Plane) {a b c e z : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (ac : Wbtw ℝ a z c) (be : Wbtw ℝ b z e) (proper : ¬ Wbtw ℝ a z b)
    (lt : dist a b < dist c e)
    (rank : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (dist a b < ·)).card ≤ 1) :
    dist a c ≠ dist a b ∧ dist b e ≠ dist a b := by
  obtain ⟨h, k⟩ := red_diagonals S ha hb hc he ac be proper lt rank
  exact ⟨fun eqn => lt.ne (eqn.symm.trans h), fun eqn => lt.ne (eqn.symm.trans k)⟩

#print axioms Erdos132.RankOneCrossing.forbidden_N
end Erdos132.RankOneCrossing
