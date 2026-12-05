import CentralTwoOutside
import OddCentralTwoOutside

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram Erdos132.TwoOutside
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem convex_core_change_instance (C : Finset Plane) (u v : DecidableEq Plane)
    (h : ∀ x ∈ C, x ∉ convexHull ℝ (↑(@Finset.erase Plane u C x) : Set Plane)) :
    ∀ x ∈ C, x ∉ convexHull ℝ (↑(@Finset.erase Plane v C x) : Set Plane) := by
  cases Subsingleton.elim u v
  exact h

/-- A centrally symmetric planar set with at least nine sites determines
at least two globally rare distances whenever a convex-position subset
omits at most two sites. The center and the two possible omissions are arbitrary. -/
theorem near_convex_two_rare (A C : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (inside : C ⊆ A) (position : ConvexCore C) (large : 9 ≤ A.card)
    (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card := by
  rcases Nat.even_or_odd A.card with ⟨m,size⟩ | odd
  · exact near_convex_even A C o symm m (by omega) inside position (by omega) near
  · refine near_convex_odd A C o symm odd inside ?_ large near
    unfold ConvexCore at position
    unfold Erdos132.AntipodalHull.InConvexPosition
    exact convex_core_change_instance C _ _ position

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.near_convex_two_rare
