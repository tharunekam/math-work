import FleetHelpers.RegisteredLinkChecks

namespace FleetHelpers.RegisteredLinks
open FleetHelpers.LinkCases FleetHelpers.MaskFamilies

/-- Every canonical old three-family with an arbitrary uniform legal link of
the required size has an explicitly identified next representative. -/
theorem canonical_extension (id : CaseID) (P : Finset (Finset (Fin (stage id).vertices)))
    (uniform : P.IsUniform 2) (card : P.card = (stage id).need)
    (safe : ∀ E ∈ family (stage id).vertices (stage id).base, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ (stage id).maps, ∃ π : Equiv.Perm (Fin ((stage id).vertices+1)),
      relabel π (extend (family (stage id).vertices (stage id).base) P) =
        family ((stage id).vertices+1) r.target :=
  canonical_of_registered registered id P uniform card safe

/-- A different distinguished vertex, or a different labelling of its deletion,
can be absorbed into the output permutation. -/
theorem labelled_extension (id : CaseID) (v : Fin ((stage id).vertices+1))
    (A P : Finset (Finset (Fin (stage id).vertices))) (π : Equiv.Perm (Fin (stage id).vertices))
    (base : relabel π A = family (stage id).vertices (stage id).base)
    (uniform : P.IsUniform 2) (card : P.card = (stage id).need)
    (safe : ∀ E ∈ A, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ (stage id).maps, ∃ σ : Equiv.Perm (Fin ((stage id).vertices+1)),
      relabel σ (extendAt v A P) = family ((stage id).vertices+1) r.target :=
  labelled_of_registered registered id v A P π base uniform card safe

#print axioms labelled_extension
end FleetHelpers.RegisteredLinks
