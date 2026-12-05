import AntipodalDeletion
import CentralAbout
import OddConvexErase

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open OMA.R_erdos_132_R1_H1_R1 (H1 H3)
open scoped Classical

/-- An odd centrally symmetric set of at least nine sites has two rare
distances whenever deleting at most two sites puts it in convex position. -/
theorem near_convex_odd_of_inputs (altman : H1) (rigidity : H3) (A C : Finset Plane)
    (o : Plane) (symm : SymmetricAbout A o) (odd : Odd A.card)
    (inside : C ⊆ A) (position : Erdos132.AntipodalHull.InConvexPosition C)
    (large : 9 ≤ A.card) (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card := by
  obtain ⟨m,size⟩ := odd
  have oa : o ∈ A := by
    by_contra absent
    obtain ⟨k,card⟩ := Erdos132.CentralParity.even_card_without_origin
      (A.map (recenter o).toEquiv.toEmbedding) (recentered_closed A o symm) (recentered_absent A o absent)
    rw [card_map] at card
    omega
  have reflection : ∀ z ∈ A, AffineEquiv.pointReflection ℝ o z ∈ A := by
    intro z hz
    rw [AffineEquiv.pointReflection_apply,vsub_eq_sub,vadd_eq_add]
    have heq : o-z+o = o+o-z := by abel
    rw [heq]
    exact symm z hz
  have vertices := Erdos132.AntipodalHull.erase_center_convex A C o reflection oa inside position
    (by omega) near
  refine odd_of_convex_erase altman rigidity A o oa m (by omega) (by omega) ?_
  intro v hv h
  apply vertices v (Finset.mem_erase.mpr (Finset.mem_erase.mp hv))
  refine convexHull_mono ?_ h
  intro z hz
  obtain ⟨zv,zo⟩ := Finset.mem_erase.mp hz
  exact Finset.mem_erase.mpr ⟨zv,Finset.mem_erase.mpr (Finset.mem_erase.mp zo)⟩

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.near_convex_odd_of_inputs
