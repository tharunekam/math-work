import FleetHelpers.MaximumDeletion
import FleetHelpers.BlowupDensity

namespace FleetHelpers.CensusInduction

open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion

/-- Each one-edge excess suffices for an upper bound, even when a hypothetical larger
counterexample initially has more edges. -/
theorem upper_of_excluded_size {n r k t : ℕ} (hrk : r ≤ k)
    (excluded : ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ¬H.ContainsCompleteHypergraph r k → H.card ≠ t+1) :
    Hypergraph.cliqueExtremalNumber n r k ≤ t := by
  obtain ⟨H,hu,hf,hsize⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n hrk
  by_contra! larger
  obtain ⟨B,hb,sz⟩ := exists_subset_card_eq (show t+1 ≤ H.card by omega)
  have freeB : ¬ B.ContainsCompleteHypergraph r k := by
    rintro ⟨S,hs,full⟩
    exact hf ⟨S,hs,full.trans hb⟩
  exact excluded B (fun e he => hu e (hb he)) freeB sz

/-- Any tetrahedron-free triple system has a labeled parent and a link satisfying all
constraints used by the native maximum-deletion enumeration. -/
theorem maximum_deletion_witness {n : ℕ} (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) (hf : ¬H.ContainsCompleteHypergraph 3 4) :
    ∃ v : Fin (n+1),
      (∀ w, (eraseVertex w H 3).card ≤ (eraseVertex v H 3).card) ∧
      H.card*(n+1-3) ≤ (n+1)*(eraseVertex v H 3).card ∧
      (eraseVertex v H 3).card + (edgeLink v H).card = H.card ∧
      (∀ i : Fin n, (edgeLink v H).card - degree (eraseVertex v H 3) i ≤ degree (edgeLink v H) i) ∧
      (∀ E ∈ eraseVertex v H 3, ¬E.powersetCard 2 ⊆ edgeLink v H) := by
  obtain ⟨v,_,maximal⟩ := (univ : Finset (Fin (n+1))).exists_max_image
    (fun w => (eraseVertex w H 3).card) univ_nonempty
  have large (w : Fin (n+1)) := maximal w (mem_univ w)
  refine ⟨v,large,?_,card_decomposition v H hu,fun i => minimum_link_degree v i H hu large,
    fun _ he => no_complete_link v H hf he⟩
  calc
    _ = ∑ w : Fin (n+1), (eraseVertex w H 3).card := (sum_deletions H hu).symm
    _ ≤ ∑ _w : Fin (n+1), (eraseVertex v H 3).card := sum_le_sum fun w _ => large w
    _ = _ := by simp

end FleetHelpers.CensusInduction
