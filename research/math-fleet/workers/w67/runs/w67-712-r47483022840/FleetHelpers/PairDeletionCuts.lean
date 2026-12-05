import FleetHelpers.MaximumDeletion

/-! The two-old-vertex lower bound on link degrees used by the exhaustive extension search. -/

namespace FleetHelpers.PairDeletionCuts

open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion

def jointDegree {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x y : V) : ℕ :=
  (H.filter fun e => x ∈ e ∧ y ∈ e).card

theorem inclusion_exclusion {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x y : V) :
    H.card + jointDegree H x y =
      (H.filter fun e => x ∉ e ∧ y ∉ e).card + degree H x + degree H y := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [jointDegree,degree]
  | @insert e H he ih =>
    by_cases hx : x ∈ e <;> by_cases hy : y ∈ e <;>
      simp [jointDegree,degree,Finset.filter_insert,he,hx,hy] at ih ⊢ <;> omega

theorem avoid_two_le {n : ℕ} (H : Finset (Finset (Fin ((n+1)+1))))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (x y : Fin ((n+1)+1)) (hne : x ≠ y) :
    (H.filter fun e => x ∉ e ∧ y ∉ e).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  let K := H.filter fun e => y ∉ e
  have ku : K.IsUniform 3 := fun e he => hu e (mem_filter.mp he).1
  have trans (e : Finset (Fin (n+1))) : y ∈ e.map x.succAboveEmb ↔ j ∈ e := by
    rw [← hj]
    change x.succAboveEmb j ∈ e.map x.succAboveEmb ↔ _
    simp
  have same : eraseVertex x K 3 = (eraseVertex x H 3).filter (fun e => j ∉ e) := by
    ext e
    simp only [K,eraseVertex,mem_filter,trans,and_assoc]
  let J := eraseVertex j (eraseVertex x H 3) 3
  have cardJ : J.card = (H.filter fun e => x ∉ e ∧ y ∉ e).card := by
    change (eraseVertex j (eraseVertex x H 3) 3).card = _
    rw [card_eraseVertex j _ (eraseVertex_uniform x H),← same,card_eraseVertex x K ku]
    simp only [K,filter_filter,and_comm]
  have Ju : J.IsUniform 3 := eraseVertex_uniform _ _
  have Jf : ¬ J.ContainsCompleteHypergraph 3 4 := eraseVertex_free j _ (eraseVertex_free x H hf)
  rw [← cardJ]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [mem_filter,mem_powerset]
  exact ⟨fun e he => mem_powersetCard.mpr ⟨subset_univ _,Ju e he⟩,Jf⟩

theorem split_joint {n : ℕ} (v : Fin (n+1)) (i j : Fin n)
    (H : Finset (Finset (Fin (n+1)))) (hu : H.IsUniform 3) :
    jointDegree (eraseVertex v H 3) i j + jointDegree (edgeLink v H) i j =
      jointDegree H (v.succAbove i) (v.succAbove j) := by
  let x := v.succAbove i
  let y := v.succAbove j
  let K := H.filter fun e => x ∈ e ∧ y ∈ e
  have ku : K.IsUniform 3 := fun e he => hu e (mem_filter.mp he).1
  have xmem (e : Finset (Fin n)) : x ∈ e.map v.succAboveEmb ↔ i ∈ e := by
    change v.succAboveEmb i ∈ e.map v.succAboveEmb ↔ _
    simp
  have ymem (e : Finset (Fin n)) : y ∈ e.map v.succAboveEmb ↔ j ∈ e := by
    change v.succAboveEmb j ∈ e.map v.succAboveEmb ↔ _
    simp
  have xv : x ≠ v := Fin.succAbove_ne v i
  have yv : y ≠ v := Fin.succAbove_ne v j
  have del : eraseVertex v K 3 = (eraseVertex v H 3).filter (fun e => i ∈ e ∧ j ∈ e) := by
    ext e
    simp only [eraseVertex,K,mem_filter,xmem,ymem,and_assoc]
  have link : edgeLink v K = (edgeLink v H).filter (fun e => i ∈ e ∧ j ∈ e) := by
    ext e
    simp only [edgeLink,K,mem_filter,mem_insert,xv,yv,false_or,xmem,ymem,and_assoc]
  simpa only [del,link,jointDegree,K,x,y] using card_decomposition v K ku

theorem joint_of_pairs {V : Type*} [DecidableEq V] (P : Finset (Finset V)) (hu : P.IsUniform 2)
    (i j : V) (hne : i ≠ j) : jointDegree P i j = if {i,j} ∈ P then 1 else 0 := by
  classical
  have onlyPair {e : Finset V} (he : e ∈ P) (hi : i ∈ e) (hj : j ∈ e) :
      e = {i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    · simp [hu e he,hne]
  by_cases hp : ({i,j} : Finset V) ∈ P
  · have eq : (P.filter fun e => i ∈ e ∧ j ∈ e) = {{i,j}} := by
      ext e
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨he,hi,hj⟩
        exact onlyPair he hi hj
      · rintro rfl
        exact ⟨hp,by simp,by simp⟩
    simp [jointDegree,eq,hp]
  · have eq : (P.filter fun e => i ∈ e ∧ j ∈ e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hi,hj⟩ := mem_filter.mp he
      exact hp (onlyPair he hi hj ▸ he)
    simp [jointDegree,eq,hp]

/-- Clear denominators and avoid natural subtraction: a completion has to leave at
most the extremal number of edges after deleting any two distinct old vertices. -/
theorem pair_degree_cut {n : ℕ} (v : Fin ((n+1)+1)) (i j : Fin (n+1)) (hne : i ≠ j)
    (H : Finset (Finset (Fin ((n+1)+1)))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card + jointDegree (eraseVertex v H 3) i j + (if {i,j} ∈ edgeLink v H then 1 else 0) ≤
      Hypergraph.cliqueExtremalNumber n 3 4 + degree (eraseVertex v H 3) i +
        degree (eraseVertex v H 3) j + degree (edgeLink v H) i + degree (edgeLink v H) j := by
  have distinct : v.succAbove i ≠ v.succAbove j := fun h => hne (v.succAboveEmb.injective h)
  have a := inclusion_exclusion H (v.succAbove i) (v.succAbove j)
  have b := avoid_two_le H hu hf (v.succAbove i) (v.succAbove j) distinct
  have c := split_joint v i j H hu
  have d := split_degree v i H hu
  have e := split_degree v j H hu
  rw [joint_of_pairs _ (link_uniform v H) i j hne] at c
  omega

#print axioms pair_degree_cut
end FleetHelpers.PairDeletionCuts
