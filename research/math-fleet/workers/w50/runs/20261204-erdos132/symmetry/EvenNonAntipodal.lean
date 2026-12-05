import CentralSaturation

namespace Erdos132.CentralSaturation

open Finset Erdos132.AntipodalGeometry Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- Every centrally symmetric configuration with at least five sites realizes a
length of even multiplicity which no antipodal pair realizes. There is no
assumption on its distance count or convexity. -/
theorem even_nonantipodal (A : Finset Plane) (symm : ClosedUnderNeg A) (large : 5 ≤ A.card) :
    ∃ d ∈ A.offDiag.image (fun p => dist p.1 p.2), Even (pairMultiplicity A d) ∧
      ∀ z ∈ A, dist z (-z) ≠ d := by
  classical
  have absent : ¬ AllAntipodal A := fun h => by have bound := card_le_four A symm h; omega
  unfold AllAntipodal at absent
  push Not at absent
  obtain ⟨x,hx,y,hy,ne,missing⟩ := absent
  have no (z : Plane) (hz : z ∈ A) : dist z (-z) ≠ dist x y :=
    fun h => missing z hz h.symm
  refine ⟨dist x y,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,?_,no⟩
  rcases Nat.even_or_odd (pairMultiplicity A (dist x y)) with even|odd
  · exact even
  obtain ⟨z,hz,len⟩ := Erdos132.CentralParity.antipodal_of_odd A symm _ odd
  exact (no z hz len).elim


end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.even_nonantipodal
