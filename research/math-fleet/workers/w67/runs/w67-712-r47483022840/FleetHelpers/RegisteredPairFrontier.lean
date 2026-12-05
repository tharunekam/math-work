import FleetHelpers.CanonicalPairCuts
import FleetHelpers.PairDegreeFrontier

namespace FleetHelpers.RegisteredPairFrontier

open FleetHelpers.RegisteredLinks FleetHelpers.VertexLinks FleetHelpers.VertexDeletion FleetHelpers.MaskFamilies
open FleetHelpers.CanonicalPairCuts FleetHelpers.DegreeCertificate

/-- The purely numerical pair-degree premise in each order-12 certificate
follows from deleting the two old vertices in the registered hypergraph. -/
theorem meets_pairs {n cap : Nat} (v : Fin ((n+1)+1)) (π : Equiv.Perm (Fin (n+1)))
    (H : Finset (Finset (Fin ((n+1)+1)))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (base : Nat)
    (identified : relabel π (eraseVertex v H 3) = family (n+1) base)
    (triDistinct : (tripleRows (n+1)).Nodup) (pairDistinct : (pairRows (n+1)).Nodup)
    (pairTable : (pairRows (n+1)).toFinset =
      (Finset.univ : Finset (Fin (n+1))).powersetCard 2)
    (ceiling : Hypergraph.cliqueExtremalNumber n 3 4 ≤ cap) :
    PairDegreeFrontier.MeetsPairs (n+1) base H.card cap (pairMask (relabel π (edgeLink v H))) := by
  intro u w hlt
  have ne : u ≠ w := by
    intro h
    subst w
    exact (Nat.lt_irrefl _) hlt
  have bound := canonical_pair_minimum v π H hu hf base identified triDistinct pairDistinct
    pairTable u w ne
  calc
    _ ≤ H.card - Hypergraph.cliqueExtremalNumber n 3 4 -
        degreeCount (CoreDegreeFrontier.triples (n+1)).length base
          (PairDegreeFrontier.starUnion (CoreDegreeFrontier.triples (n+1)) u.val w.val) := by omega
    _ ≤ _ := bound

#print axioms meets_pairs
end FleetHelpers.RegisteredPairFrontier
