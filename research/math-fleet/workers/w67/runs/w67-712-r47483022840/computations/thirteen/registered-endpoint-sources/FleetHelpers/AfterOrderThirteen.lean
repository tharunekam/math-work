import FleetHelpers.OrderThirteenAssembly

namespace FleetHelpers.AfterOrderThirteen

open FleetHelpers.OrderThirteenAssembly FleetHelpers.VertexDeletion FleetHelpers.VertexLinks
open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks FleetHelpers.LinkCertificate
open FleetHelpers.CoreDegreeFrontier

/-- A hypothetical 221-edge family has a maximum deletion with 174 triples
and a 47-edge link. Its numerical mask is precisely a forbidden terminal link
after applying the classified deletion's vertex permutation. -/
theorem fourteen_fifteen {targets : List Nat} (cap13 : Hypergraph.cliqueExtremalNumber 13 3 4 ≤ 174)
    (cover : CoversLevel (n := 13) 174 targets) (basis : RegistrationBasis.Basis 13)
    (triplesDistinct : (tripleRows 13).Nodup)
    (blocked : ∀ b m : Nat, b ∈ targets → (present (pairs 13).length m).length = 47 →
      Legal 13 b m → MeetsMinimum 13 b 47 m → False) :
    Hypergraph.cliqueExtremalNumber 14 3 4 = 220 ∧
      Hypergraph.cliqueExtremalNumber 15 3 4 = 275 := by
  have upper : Hypergraph.cliqueExtremalNumber 14 3 4 ≤ 220 := by
    apply CensusInduction.upper_of_excluded_size (by decide)
    intro H hu hf sz
    obtain ⟨v,largest,average,partition,_,_⟩ := CensusInduction.maximum_deletion_witness H hu hf
    have ceiling := (FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (eraseVertex_uniform v H)
      (eraseVertex_free v H hf)).trans cap13
    change H.card*11 ≤ 14*(eraseVertex v H 3).card at average
    rw [sz] at average
    have size : (eraseVertex v H 3).card = 174 := by omega
    have linkSize : (edgeLink v H).card = 47 := by omega
    obtain ⟨i,b,π,lookup,identified⟩ := cover _ (eraseVertex_uniform v H) (eraseVertex_free v H hf) size
    have w := PredecessorGeometry.admissible (cap := Hypergraph.cliqueExtremalNumber 12 3 4)
      v π H hu hf largest b identified basis triplesDistinct (Nat.le_refl _)
    exact blocked b (pairMask (relabel π (edgeLink v H))) (List.mem_of_getElem? lookup)
      (w.count.trans linkSize) w.legal (linkSize ▸ w.single)
  exact ⟨le_antisymm upper FourteenReduction.cyclic_lower.2.1,FourteenReduction.fifteen_of_fourteen upper⟩

#print axioms fourteen_fifteen
end FleetHelpers.AfterOrderThirteen
