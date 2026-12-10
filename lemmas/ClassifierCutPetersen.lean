import ClassifierFiveOfCut
import ClassifierPetersen

/-! # Interface between the distance-graph cut theorem and the Petersen geometry.
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Finset Erdos64Cage35 Cage70.Geometry Cage70.PartialHall

theorem five_centers {R : V → V → Bool} (h : HasFive R) :
    ∃ S, Petersen.Five R S := by
  obtain ⟨S,sz,far⟩ := h
  refine ⟨S,sz,?_⟩
  intro i hi j hj ne
  obtain ⟨_,nl,nw⟩ := far i hi j hj ne
  apply mem_compl.mpr
  intro hit
  rcases (mem_filter.mp hit).2 with e | c | ⟨k,u,v⟩
  · exact ne e.symm
  · exact nl c
  · exact nw k ⟨u,v⟩

theorem petersen_of_cut {R : V → V → Bool} (h : ValidInc 35 R)
    (cut : Cut (distantMatrix R) ∨ Cut (distantMatrix (fun l x => R x l))) :
    (∃ S, Petersen.Five R S) ∨ (∃ S, Petersen.Five (fun l x => R x l) S) :=
  (five_of_cut h cut).imp five_centers five_centers

end Cage70.Fiber
#print axioms Cage70.Fiber.petersen_of_cut
