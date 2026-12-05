import FleetHelpers.CensusInduction
import FleetHelpers.PairDeletionCuts

namespace FleetHelpers.MaximumPairGluing

open Finset FleetHelpers.VertexDeletion FleetHelpers.MaximumDeletion FleetHelpers.PairDeletionCuts

/-- Count all deletions strictly above a threshold. Two different such
deletions supply the two overlapping parent hypergraphs in a gluing. -/
theorem high_deletion_count {n : Nat} (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) (top threshold : Nat)
    (cap : ∀ v : Fin (n+1), (eraseVertex v H 3).card ≤ top) :
    H.card*(n+1-3) ≤ (n+1)*threshold +
      (univ.filter (fun v : Fin (n+1) => threshold < (eraseVertex v H 3).card)).card*(top-threshold) := by
  let d := fun v : Fin (n+1) => (eraseVertex v H 3).card
  have point (v) : d v ≤ threshold + (if threshold < d v then 1 else 0)*(top-threshold) := by
    have bound : d v ≤ top := cap v
    by_cases good : threshold < d v <;> simp [good] <;> omega
  calc
    _ = ∑ v : Fin (n+1), d v := (sum_deletions H hu).symm
    _ ≤ ∑ v : Fin (n+1), (threshold + (if threshold < d v then 1 else 0)*(top-threshold)) :=
      sum_le_sum fun v _ => point v
    _ = _ := by rw [sum_add_distrib,← sum_mul,card_filter]; simp [d]

theorem three_maximum_405 (H : Finset (Finset (Fin 18))) (hu : H.IsUniform 3) (hc : H.card = 485)
    (cap : ∀ v : Fin 18, (eraseVertex v H 3).card ≤ 405) :
    3 ≤ (univ.filter (fun v : Fin 18 => (eraseVertex v H 3).card = 405)).card := by
  have b := high_deletion_count H hu 405 404 cap
  have eq : (univ.filter (fun v : Fin 18 => 404 < (eraseVertex v H 3).card)) =
      univ.filter (fun v : Fin 18 => (eraseVertex v H 3).card = 405) := by
    ext v
    have hv := cap v
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [hc,eq] at b
  omega

theorem four_maximum_485 (H : Finset (Finset (Fin 19))) (hu : H.IsUniform 3) (hc : H.card = 575)
    (cap : ∀ v : Fin 19, (eraseVertex v H 3).card ≤ 485) :
    4 ≤ (univ.filter (fun v : Fin 19 => (eraseVertex v H 3).card = 485)).card := by
  have b := high_deletion_count H hu 485 484 cap
  have eq : (univ.filter (fun v : Fin 19 => 484 < (eraseVertex v H 3).card)) =
      univ.filter (fun v : Fin 19 => (eraseVertex v H 3).card = 485) := by
    ext v
    have hv := cap v
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [hc,eq] at b
  omega

/-- If two deletion parents have sizes s and t and their common core size c,
then the triples using both distinguished vertices have size M+c-s-t. -/
theorem common_vertex_count {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x y : V) :
    H.card + (H.filter fun e => x ∉ e ∧ y ∉ e).card =
      (H.filter fun e => x ∉ e).card + (H.filter fun e => y ∉ e).card + jointDegree H x y := by
  have a := inclusion_exclusion H x y
  have b := H.card_filter_add_card_filter_not (fun e => x ∈ e)
  have c := H.card_filter_add_card_filter_not (fun e => y ∈ e)
  unfold degree at a
  omega

private theorem three_of_four :
    ∀ s ∈ (univ : Finset (Fin 4)).powersetCard 3, ∃ i : Fin 4, s = univ.erase i := by decide +kernel

/-- For four distinguished vertices, the two old link edges and the two
triples using both marked vertices cannot occur simultaneously. -/
theorem forbidden_four_faces {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (f : Fin 4 ↪ V)
    (faces : ∀ i : Fin 4, (univ.erase i).map f ∈ H) : False := by
  apply hf
  refine ⟨(univ : Finset (Fin 4)).map f,by simp,?_⟩
  intro t ht
  obtain ⟨inside,htc⟩ := mem_powersetCard.mp ht
  obtain ⟨s,_,rfl⟩ := subset_map_iff.mp inside
  rw [card_map] at htc
  obtain ⟨i,rfl⟩ := three_of_four s (mem_powersetCard.mpr ⟨subset_univ _,htc⟩)
  exact faces i

end FleetHelpers.MaximumPairGluing
