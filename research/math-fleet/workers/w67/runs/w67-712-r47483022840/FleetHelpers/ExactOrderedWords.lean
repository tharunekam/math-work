import FleetHelpers.RepeatedWords

namespace FleetHelpers.ExactOrderedWords
open Finset FleetHelpers.RepeatedWords FleetHelpers.OrderedTripleCount
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A full three-edge predicate splits its accepted ordered words into six
proper words per edge and the three marked words for each admissible double. -/
theorem count (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (P : V→V→V→Prop) [DecidablePred (fun t : V×V×V=>P t.1 t.2.1 t.2.2)]
    (proper : ∀ i j k,distinct (i,j,k) → (({i,j,k}:Finset V)∈H ↔ P i j k))
    (A : Finset (V×V)) (loop : ∀ p∈A,p.1≠p.2)
    (repeats : ∀ p∈A,P p.1 p.1 p.2 ∧ P p.1 p.2 p.1 ∧ P p.2 p.1 p.1)
    (all : ∀ i j k,P i j k → ¬ distinct (i,j,k) → ∃ l : Fin 3,∃ p∈A,word (l,p)=(i,j,k)) :
    6*H.card+3*A.card=(univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card := by
  let U := (records H).image triple
  let L := (univ : Finset (Fin 3)) ×ˢ A
  let W := L.image word
  have inj : Set.InjOn word (L : Set (Fin 3 × (V×V))) := by
    rintro ⟨l,i,j⟩ h ⟨m,a,b⟩ h' eq
    have e := congrArg decode eq
    simpa only [decode_word l i j (loop (i,j) (mem_product.mp h).2),
      decode_word m a b (loop (a,b) (mem_product.mp h').2)] using e
  have forward : 6*H.card+3*A.card≤(univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card := by
    apply augmented H hu P _ A loop repeats
    intro i j k he
    have card := hu _ he
    have ds : distinct (i,j,k) := by
      unfold distinct
      dsimp
      constructor
      · rintro rfl; by_cases eq : i=k <;> simp [eq] at card
      constructor
      · rintro rfl; by_cases eq : i=j <;> simp [eq,Ne.symm] at card
      · rintro rfl; by_cases eq : i=j <;> simp [eq] at card
    exact (proper _ _ _ ds).mp he
  apply le_antisymm forward
  calc
    _ ≤ (U∪W).card := by
      apply card_le_card
      rintro ⟨i,j,k⟩ h
      have valid := (mem_filter.mp h).2
      by_cases d : distinct (i,j,k)
      · apply mem_union_left
        apply mem_image.mpr
        refine ⟨⟨{i,j,k},i,j,k⟩,?_,rfl⟩
        obtain ⟨ij,ik,jk⟩ := d
        have edge := (proper i j k ⟨ij,ik,jk⟩).mpr valid
        simpa [records,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk] using edge
      · obtain ⟨l,p,hp,hw⟩ := all i j k valid d
        exact mem_union_right _ (mem_image.mpr ⟨(l,p),mem_product.mpr ⟨mem_univ _,hp⟩,hw⟩)
    _ ≤ U.card+W.card := card_union_le _ _
    _ = _ := by
      simp only [U,W,card_image_of_injOn (injective_on H hu),card_records H hu,
        card_image_of_injOn inj,L,card_product,card_univ,Fintype.card_fin]

#print axioms count
end FleetHelpers.ExactOrderedWords
