import FleetHelpers.SevenFiveCover
import FleetHelpers.Deletion

/-! W67 same-generation scheduled helper, disjoint from the foreground
tetrahedron orbit computations. Register the seven-vertex (5,3) upper
certificate and propagate it; the affine-plane witness gives the exact
nine-vertex (5,3) finite value. These are bounds, not a root solution. -/

namespace FleetHelpers.SevenFiveRegistered

open Finset
open FleetHelpers.SevenFiveCover

private def asSet (l : List Nat) : Finset (Fin 7) :=
  (l.map (Fin.ofNat 7)).toFinset

private def allTriples : List (Finset (Fin 7)) := triples.map asSet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table :
    allTriples.Nodup ∧ allTriples.toFinset =
      (univ : Finset (Fin 7)).powersetCard 3 ∧ allTriples.toFinset.card = 35 := by
  decide +kernel

private theorem quint_table :
    ∀ q ∈ quints, (asSet q).card = 5 ∧
      ∀ e ∈ (asSet q).powersetCard 3,
        ∃ t ∈ triples, asSet t = e ∧ ∀ v ∈ t, v ∈ q := by
  decide +kernel

theorem card_le_thirty (H : Finset (Finset (Fin 7))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 5) : H.card ≤ 30 := by
  let chosen := triples.filter (fun t => decide (asSet t ∉ H))
  have hs : chosen.Sublist triples :=
    List.filter_sublist (p := fun t => decide (asSet t ∉ H)) (l := triples)
  have covers : ∀ q ∈ quints, ∃ e ∈ chosen, ∀ v ∈ e, v ∈ q := by
    intro q hq
    obtain ⟨hsize, htable⟩ := quint_table q hq
    obtain ⟨e, he, hm⟩ : ∃ e ∈ (asSet q).powersetCard 3, e ∉ H := by
      by_contra! h
      exact hf ⟨asSet q, hsize, h⟩
    obtain ⟨t, ht, eq, inside⟩ := htable e he
    exact ⟨t, List.mem_filter.mpr ⟨ht, by simpa [eq] using hm⟩, inside⟩
  have hmin := every_quint_contains_triple_needs_five hs covers
  have hsub : H ⊆ allTriples.toFinset := by
    rw [table.2.1]
    exact fun e he => mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩
  have eq : chosen.map asSet = allTriples.filter (fun e => decide (e ∉ H)) := by
    unfold allTriples
    rw [List.filter_map]
    rfl
  have hfilter :
      (allTriples.filter (fun e => decide (e ∉ H))).toFinset = allTriples.toFinset \ H := by
    ext e
    simp
  have hc := List.toFinset_card_of_nodup (table.1.filter (fun e => decide (e ∉ H)))
  rw [hfilter, ← eq, List.length_map] at hc
  have hp := card_sdiff_add_card_eq_card hsub
  rw [table.2.2, hc] at hp
  omega

theorem upper_seven : Hypergraph.cliqueExtremalNumber 7 3 5 ≤ 30 := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hsub, hfree⟩ :=
    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hH
  exact card_le_thirty H (fun e he =>
    (mem_powersetCard.mp (mem_powerset.mp hsub he)).2) hfree

/-- The lines of the affine plane over the field of order three, with
vertices labeled 3a+b. Every five-set contains a line. -/
def affineLines : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,3,6},{0,4,8},{0,5,7},{1,3,8},{1,4,7},
   {1,5,6},{2,3,7},{2,4,6},{2,5,8},{3,4,5},{6,7,8}}

def affineFamily : Finset (Finset (Fin 9)) :=
  univ.powersetCard 3 \ affineLines

theorem affine_lower : 72 ≤ Hypergraph.cliqueExtremalNumber 9 3 5 := by
  have hcard : affineFamily.card = 72 := by decide +kernel
  have hfinite : ∀ Q ∈ (univ : Finset (Fin 9)).powersetCard 5,
      ¬ Q.powersetCard 3 ⊆ affineFamily := by decide +kernel
  have hfree : ¬ affineFamily.ContainsCompleteHypergraph 3 5 := by
    rintro ⟨Q,hQ,hsub⟩
    exact hfinite Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) hsub
  rw [← hcard]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨sdiff_subset,hfree⟩

theorem exact_nine : Hypergraph.cliqueExtremalNumber 9 3 5 = 72 := by
  apply Nat.le_antisymm _ affine_lower
  have h8 : Hypergraph.cliqueExtremalNumber 8 3 5 * 5 ≤
      8 * Hypergraph.cliqueExtremalNumber 7 3 5 :=
    FleetHelpers.Deletion.deletion_count 7 3 5 (by decide)
  have h9 : Hypergraph.cliqueExtremalNumber 9 3 5 * 6 ≤
      9 * Hypergraph.cliqueExtremalNumber 8 3 5 :=
    FleetHelpers.Deletion.deletion_count 8 3 5 (by decide)
  have h7 := upper_seven
  omega

end FleetHelpers.SevenFiveRegistered
