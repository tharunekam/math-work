import Support
import Mathlib.Combinatorics.Hall.Finite

/-!
Selected mixed-witness pairs in a joint replacement of an exact critical
graph satisfy Hall's condition. The hypothesis covers every forbidden clique
by one selected old-new pair, not necessarily all of its crossing pairs.
-/

namespace Erdos77JointWitnessHall

/-- Any old-new pair relation hitting every forbidden clique admits a
matching covering every new vertex when the original old order is at the
Ramsey threshold minus one. The same conclusion holds even if the selected
relation is much smaller than the complete witness incidence relation. -/
theorem selected_witness_hall {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph (V ⊕ W)) (k : ℕ) (A : W → Finset V)
    (hR : SimpleGraph.classicalRamsey k k ≤ Fintype.card V + 1)
    (hcover : ∀ K : Finset (V ⊕ W),
      (G.IsNClique k K ∨ Gᶜ.IsNClique k K) →
        ∃ w : W, Sum.inr w ∈ K ∧ ∃ v ∈ A w, Sum.inl v ∈ K) :
    ∃ f : W → V, Function.Injective f ∧ ∀ w, f w ∈ A w := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro T
  by_contra! hlt
  let L : Finset V := Finset.univ \ T.biUnion A
  let il : V ↪ V ⊕ W := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  let ir : W ↪ V ⊕ W := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  let U : Finset (V ⊕ W) := L.map il ∪ T.map ir
  have hd : Disjoint (L.map il) (T.map ir) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hx
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hy
    have h := hv.trans hw.symm
    change Sum.inl v = Sum.inr w at h
    cases h
  have hLcard : L.card = Fintype.card V - (T.biUnion A).card := by
    change (Finset.univ \ T.biUnion A).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hUcard : U.card = Fintype.card V - (T.biUnion A).card + T.card := by
    change (L.map il ∪ T.map ir).card = _
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hLcard]
  have hB : (T.biUnion A).card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card (Finset.subset_univ (T.biUnion A)))
  have hramsey : SimpleGraph.classicalRamsey k k ≤ U.card := by omega
  have hleft (v : V) (hv : Sum.inl v ∈ U) : v ∈ L := by
    change Sum.inl v ∈ L.map il ∪ T.map ir at hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
      change Sum.inl u = Sum.inl v at he
      exact (Sum.inl.inj he) ▸ hu
    · obtain ⟨w,_,he⟩ := Finset.mem_map.mp h
      change Sum.inr w = Sum.inl v at he
      cases he
  have hright (w : W) (hw : Sum.inr w ∈ U) : w ∈ T := by
    change Sum.inr w ∈ L.map il ∪ T.map ir at hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨v,_,he⟩ := Finset.mem_map.mp h
      change Sum.inl v = Sum.inr w at he
      cases he
    · obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
      change Sum.inr u = Sum.inr w at he
      exact (Sum.inr.inj he) ▸ hu
  have havoid (K : Finset (V ⊕ W)) (hKU : K ⊆ U)
      (hK : G.IsNClique k K ∨ Gᶜ.IsNClique k K) : False := by
    obtain ⟨w,hw,v,hv,hvK⟩ := hcover K hK
    have hwT := hright w (hKU hw)
    have hvL := hleft v (hKU hvK)
    change v ∈ Finset.univ \ T.biUnion A at hvL
    exact (Finset.mem_sdiff.mp hvL).2 (Finset.mem_biUnion.mpr ⟨w,hwT,hv⟩)
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k U hramsey with
    ⟨K,hKU,hK⟩ | ⟨K,hKU,hK⟩
  · exact havoid K hKU (Or.inl hK)
  · exact havoid K hKU (Or.inr hK)

end Erdos77JointWitnessHall

#print axioms Erdos77JointWitnessHall.selected_witness_hall
