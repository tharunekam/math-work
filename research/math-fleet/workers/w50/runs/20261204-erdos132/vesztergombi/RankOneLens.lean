import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Linarith

namespace Erdos132.RankOneLens
open AffineSubspace EuclideanGeometry Module
open scoped Classical EuclideanSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two centers equidistant from x and y and the midpoint of x,y lie on their
common perpendicular bisector, which is a line in the plane. -/
theorem centers_collinear {p a x y : Plane} (hxy : x ≠ y)
    (hp : dist p x = dist p y) (ha : dist a x = dist a y) :
    Collinear ℝ ({a, p, midpoint ℝ x y} : Set Plane) := by
  let B := perpBisector x y
  have sub : affineSpan ℝ ({a, p, midpoint ℝ x y} : Set Plane) ≤ B := by
    apply affineSpan_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_perpBisector_iff_dist_eq.mpr ha
    · exact mem_perpBisector_iff_dist_eq.mpr hp
    · exact midpoint_mem_perpBisector x y
  have bound := Submodule.finrank_mono (direction_le sub)
  rw [direction_affineSpan] at bound
  have one : finrank ℝ B.direction = 1 := by
    dsimp [B]
    rw [direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr hxy.symm)
  exact collinear_iff_finrank_le_one.mpr (bound.trans one.le)

/-- If p sees two sites at the shorter radius d and a sees both at the longer
radius D, the two short-diagonal bounds force p inside the triangle a,x,y. -/
theorem center_between {p a x y : Plane} {d D : ℝ} (hxy : x ≠ y)
    (hpx : dist p x = d) (hpy : dist p y = d) (hax : dist a x = D) (hay : dist a y = D)
    (hdD : d < D) (hpa : dist p a ≤ d) (hdiam : dist x y ≤ D) :
    Wbtw ℝ a p (midpoint ℝ x y) := by
  let m := midpoint ℝ x y
  let s := dist x y / 2
  have hs : 0 < s := half_pos (dist_pos.mpr hxy)
  have hd : 0 ≤ d := by rw [← hpx]; exact dist_nonneg
  have hD : 0 ≤ D := hd.trans hdD.le
  have pSq : d^2 = (dist p m)^2 + s^2 := by
    have eqn := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq p x y
    rw [hpx, hpy] at eqn
    dsimp [m, s]
    linarith only [eqn]
  have aSq : D^2 = (dist a m)^2 + s^2 := by
    have eqn := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq a x y
    rw [hax, hay] at eqn
    dsimp [m, s]
    linarith only [eqn]
  have order : dist p m < dist a m := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [pSq, aSq, (sq_lt_sq₀ hd hD).mpr hdD]
  have ha0 := lt_of_le_of_lt dist_nonneg order
  have hpadd : d ≤ dist p m + s := by
    apply (sq_le_sq₀ hd (add_nonneg dist_nonneg hs.le)).mp
    nlinarith only [pSq, mul_nonneg (dist_nonneg (x := p) (y := m)) hs.le]
  have haadd : D < dist a m + s := by
    apply (sq_lt_sq₀ hD (add_nonneg dist_nonneg hs.le)).mp
    nlinarith only [aSq, mul_pos ha0 hs]
  have col := centers_collinear hxy (hpx.trans hpy.symm) (hax.trans hay.symm)
  rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h
  · have between : dist p m + dist m a = dist p a := h.dist_add_dist
    rw [dist_comm m a] at between
    have diameter : 2 * s ≤ D := by dsimp [s]; linarith only [hdiam]
    exfalso
    linarith only [hpadd, haadd, between, hpa, diameter]
  · have between : dist m a + dist a p = dist m p := h.dist_add_dist
    rw [dist_comm m a, dist_comm m p] at between
    exfalso
    linarith only [order, between, dist_nonneg (x := a) (y := p)]

/-- An extreme site p has at most one d-neighbor which is diametrical to
a prescribed site at distance at most d from p. -/
theorem common_neighbors_le_one (S : Finset Plane) {p a : Plane} {d D : ℝ}
    (ha : a ∈ S) (extreme : p ∉ convexHull ℝ ((S.erase p : Finset Plane) : Set Plane))
    (hd : 0 < d) (hdD : d < D) (hpa : dist p a ≤ d)
    (diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.filter (fun w => dist p w = d ∧ dist a w = D)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxS, hpx, hax⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hpy, hay⟩ := Finset.mem_filter.mp hy
  have ap : a ≠ p := by rintro rfl; linarith only [hpx, hax, hdD]
  have xp : x ≠ p := (dist_pos.mp (show 0 < dist p x by rw [hpx]; exact hd)).symm
  have yp : y ≠ p := (dist_pos.mp (show 0 < dist p y by rw [hpy]; exact hd)).symm
  let K := convexHull ℝ ((S.erase p : Finset Plane) : Set Plane)
  have inside {z : Plane} (hne : z ≠ p) (hz : z ∈ S) : z ∈ K :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hne, hz⟩)
  have conv : Convex ℝ K := convex_convexHull ℝ _
  have between := center_between hxy hpx hpy hax hay hdD hpa (diam x hxS y hyS)
  exact extreme (conv.mem_of_wbtw between (inside ap ha)
    (conv.midpoint_mem (inside xp hxS) (inside yp hyS)))

#print axioms Erdos132.RankOneLens.common_neighbors_le_one
end Erdos132.RankOneLens
