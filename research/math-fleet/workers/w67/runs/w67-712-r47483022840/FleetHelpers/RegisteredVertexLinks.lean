import FleetHelpers.RegisteredLinks
import FleetHelpers.VertexLinks

namespace FleetHelpers.RegisteredVertexLinks
open FleetHelpers.LinkCases FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

/-- Transfer the certified link classification to an actual registered family
with an arbitrary distinguished vertex and deletion isomorphism. -/
theorem classify_family (id : CaseID) (H : Finset (Finset (Fin ((stage id).vertices+1))))
    (v : Fin ((stage id).vertices+1)) (π : Equiv.Perm (Fin (stage id).vertices))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (base : relabel π (eraseVertex v H 3) = family (stage id).vertices (stage id).base)
    (card : (edgeLink v H).card = (stage id).need) :
    ∃ r ∈ (stage id).maps, ∃ σ : Equiv.Perm (Fin ((stage id).vertices+1)),
      relabel σ H = family ((stage id).vertices+1) r.target := by
  obtain ⟨r,hr,σ,eq⟩ := labelled_extension id v (eraseVertex v H 3) (edgeLink v H) π base
    (link_uniform v H) card (fun _ he => no_complete_link v H hf he)
  have restore : extendAt v (eraseVertex v H 3) (edgeLink v H) = H := by
    simpa only [extendAt, relabel, Finset.map_eq_image, Fin.coe_succAboveEmb] using reconstruct v H hu
  exact ⟨r,hr,σ,restore ▸ eq⟩

#print axioms classify_family
end FleetHelpers.RegisteredVertexLinks
