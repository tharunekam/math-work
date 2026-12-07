import MatchingEndpoints

namespace Erdos132.TenSparseCore
open Finset Erdos132.RareEdgeDeletion Erdos132.MatchingEndpoints

variable {α : Type*} [DecidableEq α]

def Covers (C : Finset α) (E : Finset (α×α)) : Prop :=
  ∀q∈E,q.1∈C ∨ q.2∈C

def Independent (U : Finset α) (E : Finset (α×α)) : Prop :=
  ∃K⊆U,K.card=6 ∧ ∀q∈E,q.1∉K ∨ q.2∉K

private theorem from_cover (U C : Finset α) (E : Finset (α×α)) (size : U.card=10)
    (small : C.card≤4) (hit : Covers C E) : Independent U E := by
  have split := card_sdiff_add_card_inter U C
  have bound : (U∩C).card≤C.card := card_le_card inter_subset_right
  obtain ⟨K,sub,num⟩ := exists_subset_card_eq (show 6≤(U\C).card by omega)
  refine ⟨K,fun _ h => (mem_sdiff.mp (sub h)).1,num,?_⟩
  intro q hq
  rcases hit q hq with h|h
  · exact Or.inl (fun hk => (mem_sdiff.mp (sub hk)).2 h)
  · exact Or.inr (fun hk => (mem_sdiff.mp (sub hk)).2 h)

private theorem fst_cover (E : Finset (α×α)) : Covers (E.image Prod.fst) E :=
  fun _ h => Or.inl (mem_image_of_mem _ h)

private theorem add_vertex (x : α) (E : Finset (α×α)) (C : Finset α)
    (old : Covers C (E\incident E x)) : Covers (insert x C) E := by
  intro q hq
  by_cases h : q∈incident E x
  · rcases (mem_filter.mp h).2 with a|b
    · exact Or.inl (mem_insert.mpr (Or.inl a))
    · exact Or.inr (mem_insert.mpr (Or.inl b))
  · rcases old q (mem_sdiff.mpr ⟨hq,h⟩) with a|b
    · exact Or.inl (mem_insert_of_mem a)
    · exact Or.inr (mem_insert_of_mem b)

private theorem incident_two (E : Finset (α×α)) (adj : Adjacent E) :
    ∃x,2≤(incident E x).card := by
  obtain ⟨e,he,f,hf,ne,x,a,b⟩ := adj
  refine ⟨x,one_lt_card.mpr ⟨e,?_,f,?_,ne⟩⟩
  · exact mem_filter.mpr ⟨he,a.imp Eq.symm Eq.symm⟩
  · exact mem_filter.mpr ⟨hf,b.imp Eq.symm Eq.symm⟩

private theorem shorten (E : Finset (α×α)) (adj : Adjacent E) :
    ∃C : Finset α,C.card+1≤E.card ∧ Covers C E := by
  obtain ⟨x,two⟩ := incident_two E adj
  let H := E\incident E x
  have sub : incident E x⊆E := filter_subset _ _
  have split : H.card+(incident E x).card=E.card := card_sdiff_add_card_eq_card sub
  have low : (H.image Prod.fst).card≤H.card := card_image_le
  have bump := card_insert_le x (H.image Prod.fst)
  exact ⟨insert x (H.image Prod.fst),by omega,add_vertex x E _ (fst_cover H)⟩

/-- A graph of at most six edges on ten sites without an independent
six-set is a perfect matching, or it has a degree-two vertex whose
deletion leaves a matching of four edges on eight sites. -/
theorem structure_of_small (U : Finset α) (E : Finset (α×α)) (size : U.card=10)
    (small : E.card≤6) (simple : ∀q∈E,q.1≠q.2) (sub : support E⊆U) :
    Independent U E ∨
      (E.card=5 ∧ ¬Adjacent E ∧ support E=U) ∨
      (E.card=6 ∧ ∃x∈U,(incident E x).card=2 ∧
        (E\incident E x).card=4 ∧ ¬Adjacent (E\incident E x) ∧
        (support (E\incident E x)).card=8) := by
  classical
  by_cases core : Independent U E
  · exact Or.inl core
  right
  have minSize (C : Finset α) (hits : Covers C E) : 5≤C.card := by
    by_contra! tiny
    exact core (from_cover U C E size (by omega) hits)
  by_cases pair : Adjacent E
  · obtain ⟨x,two⟩ := incident_two E pair
    let H := E\incident E x
    have subInc : incident E x⊆E := filter_subset _ _
    have split : H.card+(incident E x).card=E.card := card_sdiff_add_card_eq_card subInc
    have fstBound : (H.image Prod.fst).card≤H.card := card_image_le
    have bump := card_insert_le x (H.image Prod.fst)
    have bound := minSize _ (add_vertex x E _ (fst_cover H))
    have four : H.card=4 := by omega
    have deg : (incident E x).card=2 := by omega
    have all : E.card=6 := by omega
    have matching : ¬Adjacent H := by
      intro clash
      obtain ⟨C,sm,cover⟩ := shorten H clash
      have lower := minSize _ (add_vertex x E C cover)
      have upper := card_insert_le x C
      omega
    have pos : 0<(incident E x).card := by omega
    obtain ⟨q,inside⟩ := card_pos.mp pos
    obtain ⟨hq,ends⟩ := mem_filter.mp inside
    have present : x∈U := by
      rcases ends with first|last
      · exact sub (mem_union_left _ (mem_image.mpr ⟨q,hq,first⟩))
      · exact sub (mem_union_right _ (mem_image.mpr ⟨q,hq,last⟩))
    refine Or.inr ⟨all,x,present,deg,four,matching,?_⟩
    rw [matching_support H (fun q h => simple q (mem_sdiff.mp h).1) matching,four]
  · have count := matching_support E simple pair
    have upper := card_le_card sub
    have lower := minSize _ (fst_cover E)
    have fstBound : (E.image Prod.fst).card≤E.card := card_image_le
    have five : E.card=5 := by omega
    exact Or.inl ⟨five,pair,eq_of_subset_of_card_le sub (by omega)⟩

end Erdos132.TenSparseCore
#print axioms Erdos132.TenSparseCore.structure_of_small
