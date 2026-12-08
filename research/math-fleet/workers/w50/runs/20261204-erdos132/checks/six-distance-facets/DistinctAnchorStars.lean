import CollinearRare
import ScarceColourCover
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos132.DistinctAnchorStars
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)

/-- Every set of planar sites giving the same individual distances to two
distinct targets lies in their common perpendicular bisector. -/
theorem collinear_eqdist (H : Finset Plane) {x y : Plane} (xy : x≠y)
    (same : ∀ a∈H,dist a x=dist a y) : Collinear ℝ (H : Set Plane) := by
  let M := AffineSubspace.perpBisector x y
  have subset : (H : Set Plane)⊆(M : Set Plane) := fun a ha =>
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (same a ha)
  have whole : Module.finrank ℝ Plane=2 := finrank_euclideanSpace_fin
  have one : Module.finrank ℝ M.direction≤1 := by
    have upper := M.direction.finrank_le
    by_contra larger
    have eq : Module.finrank ℝ M.direction=Module.finrank ℝ Plane := by omega
    have top := Submodule.eq_top_of_finrank_eq eq
    have nonempty : (M : Set Plane).Nonempty := AffineSubspace.perpBisector_nonempty
    have aff : M=⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty nonempty).mp top
    exact xy (AffineSubspace.perpBisector_eq_top.mp aff)
  apply collinear_iff_finrank_le_one.mpr
  have v : vectorSpan ℝ (H : Set Plane)≤M.direction := vectorSpan_mono ℝ subset
  exact (Submodule.finrank_mono v).trans one

/-- A finite pin set with fewer than |H|−1 actual distances distinguishes any
two targets by their distance stars. No convexity or circularity is required. -/
theorem identifies (H : Finset Plane) (few : (spectrum H).card<H.card-1) {x y : Plane}
    (same : ∀ a∈H,dist a x=dist a y) : x=y := by
  by_contra xy
  have line := collinear_eqdist H xy same
  have lower := CollinearRare.pred_card_le_rare H line
  rw [CollinearRare.rare_eq_realized H line] at lower
  exact (not_le_of_gt few) lower

theorem seven_pins (H : Finset Plane) (size : H.card=7) (levels : (spectrum H).card≤4)
    {x y : Plane} (same : ∀ p∈H,dist p x=dist p y) : x=y :=
  identifies H (by omega) same

end Erdos132.DistinctAnchorStars
#print axioms Erdos132.DistinctAnchorStars.collinear_eqdist
#print axioms Erdos132.DistinctAnchorStars.identifies
#print axioms Erdos132.DistinctAnchorStars.seven_pins
