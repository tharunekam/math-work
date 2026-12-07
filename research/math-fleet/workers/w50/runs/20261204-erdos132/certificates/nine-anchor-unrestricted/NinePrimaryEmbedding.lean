import PhysicalPrimaryCatalogue
import NineShortMatchingGeometry

namespace Erdos132.NineShortMatchingIndex

open Erdos132.PhysicalPrimaryCatalogue (Covers)
open Erdos132.PlanarGram (Plane)

abbrev keys := rows.map Row.key

theorem primary_presented_of_realizable_embeddings (cover : Covers 9 6 keys)
    {B : Finset Plane} (size : B.card=9)
    (few : (B.offDiag.image (fun e => dist e.1 e.2)).card≤6) : PrimaryPresented B := by
  obtain ⟨key,member,nz,q,shape⟩ :=
    Erdos132.PhysicalPrimaryCatalogue.locate cover (by decide) size few
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp member
  subst key
  exact ⟨r,hr,nz,q,shape⟩

end Erdos132.NineShortMatchingIndex

#print axioms Erdos132.NineShortMatchingIndex.primary_presented_of_realizable_embeddings
