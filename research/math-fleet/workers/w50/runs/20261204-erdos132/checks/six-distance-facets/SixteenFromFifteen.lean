import RegularEndpointBoundary
import PhysicalLatticeParents

namespace Erdos132.EndpointDeletions

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SmallSevenLengthModels (catalogue15)
open Erdos132.PhysicalLatticeParents (Realization fifteen_parent_has_heavy_length)

/-- All geometric conditions are exchanged for the published fifteen-site
classification: a regular 15-gon or one of its fifteen lattice alternatives
up to metric similarity. Frequencies and deletions themselves are canonical. -/
theorem sixteen_eight_colours_from_fifteen (A : Finset Plane)
    (size : A.card = 16) (eight : (spectrum A).card = 8)
    (classification : ∀ B : Finset Plane, B.card = 15 → (spectrum B).card ≤ 7 →
       regularImage 15 B ∨ ∃ xs ∈ catalogue15, Nonempty (Realization B xs)) :
    (rareDistances A).card ≠ 1 := by
  classical
  intro singleton
  obtain ⟨d,only⟩ := card_eq_one.mp singleton
  apply no_unique_at_regular_boundary A 7 15 (by decide) (by omega) eight
    (by rw [size]; decide) _ d only
  intro v hv few capped
  have erased : (A.erase v).card = 15 := by rw [card_erase_of_mem hv,size]
  rcases classification (A.erase v) erased few with regular | ⟨xs,listed,⟨model⟩⟩
  · exact regular
  · obtain ⟨t,live,over⟩ := fifteen_parent_has_heavy_length listed model
    have ceiling := capped t live
    omega

end Erdos132.EndpointDeletions

#print axioms Erdos132.EndpointDeletions.sixteen_eight_colours_from_fifteen
