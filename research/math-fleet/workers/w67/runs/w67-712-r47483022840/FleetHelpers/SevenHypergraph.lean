import FleetHelpers.SevenCover
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.SevenHypergraph
open FleetHelpers.SevenCertificate

def triples : List (Finset (Fin 7)) :=
  [{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,2,3}, {0,2,4}, {0,2,5}, {0,2,6}, {0,3,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,2,3}, {1,2,4}, {1,2,5}, {1,2,6}, {1,3,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,4}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}, {3,4,5}, {3,4,6}, {3,5,6}, {4,5,6}]

private def support (q : List Nat) : Finset (Fin 7) :=
  (q.map (fun i => triples[i]?.getD ∅)).foldr (· ∪ ·) ∅

private theorem table_valid :
    clauses.all (fun q => decide ((support q).card = 4 ∧
      ∀ e ∈ (support q).powersetCard 3,
        q.any (fun i => decide (i < 35 ∧ triples[i]? = some e)) = true)) = true := by
  decide +kernel

private theorem complete_table :
    triples.toFinset = (Finset.univ : Finset (Fin 7)).powersetCard 3 := by decide +kernel

private theorem triples_nodup : triples.Nodup := by decide +kernel

private def mark {α : Type*} [DecidableEq α] (H : Finset α) (e : α) : Int :=
  if e ∈ H then 0 else 1

private theorem sum_marks {α : Type*} [DecidableEq α] (H : Finset α) (l : List α) :
    (l.map (mark H)).sum = ((l.filter (fun e => decide (e ∉ H))).length : Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ H <;> simp [mark, ha, ih, Int.add_comm]

/-- A tetrahedron-free 3-uniform family on seven vertices has at most 23 edges. -/
theorem card_le_twenty_three (H : Finset (Finset (Fin 7))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) : H.card ≤ 23 := by
  let x := triples.map (mark H)
  have len : x.length = 35 := by rw [List.length_map]; rfl
  have box : ∀ v ∈ x, 0 ≤ v ∧ v ≤ 1 := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    unfold mark
    split <;> decide
  have hits : ∀ q ∈ clauses, ∃ i ∈ q, i < 35 ∧ x[i]? = some 1 := by
    intro q hq
    have tq := of_decide_eq_true ((List.all_eq_true.mp table_valid) q hq)
    have hn : ¬ (support q).powersetCard 3 ⊆ H := fun hs => hf ⟨support q,tq.1,hs⟩
    obtain ⟨e,he,hm⟩ : ∃ e ∈ (support q).powersetCard 3, e ∉ H := by
      by_contra h
      apply hn
      intro e he
      by_contra hm
      exact h ⟨e,he,hm⟩
    obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp (tq.2 e he)
    have hi' := of_decide_eq_true ok
    refine ⟨i, hi, hi'.1, ?_⟩
    simp [x, List.getElem?_map, hi'.2, mark, hm]
  have h12 := twelve_le x len box hits
  have hsub : H ⊆ triples.toFinset := by
    intro e he
    rw [complete_table]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩
  have filtered :
      (triples.filter (fun e => decide (e ∉ H))).toFinset = triples.toFinset \ H := by
    ext e
    simp
  have count := List.toFinset_card_of_nodup (triples_nodup.filter (fun e => decide (e ∉ H)))
  rw [filtered] at count
  have total : triples.toFinset.card = 35 := by decide +kernel
  have partition := Finset.card_sdiff_add_card_eq_card hsub
  have hsum := sum_marks H triples
  change 12 ≤ (triples.map (mark H)).sum at h12
  omega

theorem extremal_seven_le : Hypergraph.cliqueExtremalNumber 7 3 4 ≤ 23 := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter] at hH
  obtain ⟨hm,hfree⟩ := hH
  apply card_le_twenty_three H _ hfree
  intro e he
  exact (Finset.mem_powersetCard.mp ((Finset.mem_powerset.mp hm) he)).2

/-- The cyclic three-part construction, with class sizes 3, 2, and 2. -/
def witness : Finset (Finset (Fin 7)) := {{0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,2,3}, {1,2,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}, {3,4,5}, {3,4,6}}

private theorem witness_uniform :
    witness ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3 := by decide +kernel

private theorem witness_free : ¬ witness.ContainsCompleteHypergraph 3 4 := by
  have finite_check : ∀ Q ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
      ¬ Q.powersetCard 3 ⊆ witness := by decide +kernel
  rintro ⟨Q,hQ,hsub⟩
  exact finite_check Q (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hQ⟩) hsub

theorem extremal_seven : Hypergraph.cliqueExtremalNumber 7 3 4 = 23 := by
  apply Nat.le_antisymm extremal_seven_le
  calc
    23 = witness.card := by decide +kernel
    _ ≤ _ := by
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
      apply Finset.le_sup
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr witness_uniform, witness_free⟩

#print axioms extremal_seven_le
#print axioms extremal_seven
end FleetHelpers.SevenHypergraph
