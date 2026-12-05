import CentralTwoOutside

namespace Erdos132.TwoOutside

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A uniquely realized distance incident with either of the two extra sites
already forces two rare distances, without any symmetry assumption on the set. -/
theorem two_rare_of_outlier_edge (A C : Finset Plane) (inside : C ⊆ A)
    (convex : ConvexCore C) (size : 8 ≤ C.card) (even : Even C.card)
    (cut : A.card = C.card+2) {a b x : Plane} (aa : a ∈ A) (ba : b ∈ A)
    (ab : a ≠ b) (outside : a ∉ C) (xa : x ∈ A) (xc : x ∉ C) (ax : a ≠ x)
    (unique : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = dist a b →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a)) : 2 ≤ (rareDistances A).card := by
  by_contra! few
  have total := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have totalD : D.card < (rareDistances A).card + A.card/2 := by
    refine lt_of_le_of_lt (card_le_card ?_) total
    intro d hd
    simpa only [D,mem_image,mem_offDiag] using hd
  have bound : D.card ≤ C.card/2+1 := by omega
  exact outside (endpoint_in_core OMA.canonicalAltman OMA.canonicalRigidity
    A C inside convex size even (by
      change (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card/2+1
      refine (card_le_card ?_).trans bound
      intro d hd
      simpa only [D,mem_image,mem_offDiag] using hd) aa ba ab xa xc ax unique)

end Erdos132.TwoOutside

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram Erdos132.TwoOutside
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A center-free symmetric set with at most two deletions to convex position
needs no explicit parity hypothesis. -/
theorem near_convex_without_center (A C : Finset Plane) (o : Plane)
    (symm : SymmetricAbout A o) (absent : o ∉ A) (inside : C ⊆ A) (convex : ConvexCore C)
    (large : 10 ≤ A.card) (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card := by
  obtain ⟨m,num⟩ := Erdos132.CentralParity.even_card_without_origin
    (A.map (recenter o).toEquiv.toEmbedding) (recentered_closed A o symm) (recentered_absent A o absent)
  rw [card_map] at num
  exact near_convex_even A C o symm m num inside convex large near

end Erdos132.CentralSaturation

#print axioms Erdos132.TwoOutside.two_rare_of_outlier_edge
#print axioms Erdos132.CentralSaturation.near_convex_without_center
