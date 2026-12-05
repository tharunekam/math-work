import FleetHelpers.CensusInduction
import FleetHelpers.CyclicBlocks
import FleetHelpers.PairDeletionCuts
import FleetHelpers.InducedSubsetCuts

namespace FleetHelpers.NineteenReduction

open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion
open FleetHelpers.PairDeletionCuts FleetHelpers.CensusInduction FleetHelpers.InducedSubsetCuts

theorem lower_nineteen : 573 ≤ Hypergraph.cliqueExtremalNumber 19 3 4 :=
  CyclicBlocks.finite_bound 6 6 7

private theorem deletion_cap {n : ℕ} (H : Finset (Finset (Fin (n+1)))) (v : Fin (n+1))
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    (eraseVertex v H 3).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (eraseVertex_uniform v H) (eraseVertex_free v H hf)

/-- Equality in the deletion average forces regularity of every 486-edge
parent once the seventeen-vertex upper bound is available. -/
theorem regular_486 (K : Finset (Finset (Fin 18))) (hu : K.IsUniform 3)
    (hf : ¬ K.ContainsCompleteHypergraph 3 4) (hc : K.card = 486)
    (h17 : Hypergraph.cliqueExtremalNumber 17 3 4 ≤ 405) (i : Fin 18) : degree K i = 81 := by
  have cap (j : Fin 18) : (eraseVertex j K 3).card ≤ 405 := (deletion_cap K j hf).trans h17
  have exactDel : (eraseVertex i K 3).card = 405 := by
    apply le_antisymm (cap i)
    by_contra! smaller
    have bad : (∑ j : Fin 18, (eraseVertex j K 3).card) < ∑ _j : Fin 18, 405 :=
      Finset.sum_lt_sum (fun j _ => cap j) ⟨i,mem_univ _,smaller⟩
    rw [sum_deletions K hu,hc] at bad
    norm_num at bad
  have split := card_decomposition i K hu
  rw [exactDel,card_link_eq_degree i K hu,hc] at split
  omega

/-- This finite property is the conclusion to be transferred from the
catalogue's concrete perfect-matching witnesses to its labeled parents. -/
def BlocksNinety (K : Finset (Finset (Fin 18))) : Prop :=
  ∀ L : Finset (Finset (Fin 18)), L.IsUniform 2 → L.card = 90 →
    (∀ i j : Fin 18, i ≠ j → 11 ≤ jointDegree K i j →
      20 + (if {i,j} ∈ L then 1 else 0) ≤ degree L i + degree L j) → False

theorem upper_575_of_catalog
    (h17 : Hypergraph.cliqueExtremalNumber 17 3 4 ≤ 405)
    (h18 : Hypergraph.cliqueExtremalNumber 18 3 4 ≤ 486)
    (catalog : ∀ K : Finset (Finset (Fin 18)), K.IsUniform 3 →
      ¬ K.ContainsCompleteHypergraph 3 4 → K.card = 486 → BlocksNinety K) :
    Hypergraph.cliqueExtremalNumber 19 3 4 ≤ 575 := by
  apply upper_of_excluded_size (by decide)
  intro H hu hf hc
  obtain ⟨v,_,large,split,_,_⟩ := maximum_deletion_witness H hu hf
  have cap := (deletion_cap H v hf).trans h18
  have old : (eraseVertex v H 3).card = 486 := by omega
  have sz : (edgeLink v H).card = 90 := by omega
  have reg := regular_486 _ (eraseVertex_uniform v H) (eraseVertex_free v H hf) old h17
  apply catalog _ (eraseVertex_uniform v H) (eraseVertex_free v H hf) old (edgeLink v H) (link_uniform v H) sz
  intro i j distinct heavy
  have cut := pair_degree_cut v i j distinct H hu hf
  rw [reg i,reg j,hc] at cut
  omega

def BlocksInducedLink (K : Finset (Finset (Fin 18))) (size : ℕ) : Prop :=
  ∀ L : Finset (Finset (Fin 18)), L.IsUniform 2 → L.card = size →
    (∀ S : Finset (Fin 18), (K.filter (fun e => e ⊆ S)).card + (L.filter (fun p => p ⊆ S)).card ≤
      Hypergraph.cliqueExtremalNumber (S.card+1) 3 4) → False

/-- For a 575-edge family the maximum deletion has either 485 or 486 edges.
The respective link sizes and the induced-subset inequalities are exact. -/
theorem upper_574_of_two_frontiers
    (h18 : Hypergraph.cliqueExtremalNumber 18 3 4 ≤ 486)
    (frontier : ∀ K : Finset (Finset (Fin 18)), K.IsUniform 3 →
      ¬ K.ContainsCompleteHypergraph 3 4 →
      (K.card = 485 → BlocksInducedLink K 90) ∧ (K.card = 486 → BlocksInducedLink K 89)) :
    Hypergraph.cliqueExtremalNumber 19 3 4 ≤ 574 := by
  apply upper_of_excluded_size (by decide)
  intro H hu hf hc
  obtain ⟨v,_,large,split,_,_⟩ := maximum_deletion_witness H hu hf
  have cap := (deletion_cap H v hf).trans h18
  have opts : (eraseVertex v H 3).card = 485 ∨ (eraseVertex v H 3).card = 486 := by omega
  obtain ⟨lo,hi⟩ := frontier _ (eraseVertex_uniform v H) (eraseVertex_free v H hf)
  rcases opts with h | h
  · exact lo h _ (link_uniform v H) (by omega) (link_subset_bound v H hu hf)
  · exact hi h _ (link_uniform v H) (by omega) (link_subset_bound v H hu hf)

theorem predecessor_485 (K : Finset (Finset (Fin 18))) (hu : K.IsUniform 3)
    (hf : ¬ K.ContainsCompleteHypergraph 3 4) (hc : K.card = 485)
    (h17 : Hypergraph.cliqueExtremalNumber 17 3 4 ≤ 405) :
    ∃ y : Fin 18, (eraseVertex y K 3).card = 405 ∧ (edgeLink y K).card = 80 := by
  obtain ⟨y,_,large,split,_,_⟩ := maximum_deletion_witness K hu hf
  have cap := (deletion_cap K y hf).trans h17
  exact ⟨y,by omega,by omega⟩

end FleetHelpers.NineteenReduction
