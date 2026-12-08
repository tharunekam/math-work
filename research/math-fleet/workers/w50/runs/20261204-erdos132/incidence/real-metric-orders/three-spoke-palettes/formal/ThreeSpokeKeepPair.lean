import ThreeSpokeSampling

namespace Erdos132.ThreeSpokeSampling
open Finset

/-- Six outsiders can include a specified pair while retaining all three
children. The mandatory seed set has at most five elements. -/
theorem keep_six_pair {α : Type*} (S : Finset α) (g : α→Fin 3) (many : 6≤S.card)
    (occ : ∀k,∃x∈S,g x=k) (p q : α) (hp : p∈S) (hq : q∈S) :
    ∃X : Fin 6→α,Function.Injective X ∧ (∀i,X i∈S) ∧ Function.Surjective (g ∘ X) ∧
      (∃i,X i=p) ∧ (∃j,X j=q) := by
  classical
  choose pick mem val using occ
  let R := (univ : Finset (Fin 3)).image pick
  let V := insert p (insert q R)
  have rsub : R⊆S := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact mem k
  have sub : V⊆S := insert_subset hp (insert_subset hq rsub)
  have fewR : R.card≤3 := calc
    R.card ≤ (univ : Finset (Fin 3)).card := card_image_le
    _ = 3 := by decide
  have fewV : V.card≤6 := by
    have h := card_insert_le p (insert q R)
    have h' := card_insert_le q R
    change (insert p (insert q R)).card≤6
    omega
  obtain ⟨T,vt,ts,sz⟩ := exists_subsuperset_card_eq sub fewV many
  let e : T≃Fin 6 := Finset.equivFinOfCardEq sz
  let X := fun i=>(e.symm i).val
  have hit {x : α} (hx : x∈V) : ∃i,X i=x := by
    refine ⟨e ⟨x,vt hx⟩,?_⟩
    simp [X]
  refine ⟨X,fun _ _ eq=>e.symm.injective (Subtype.ext eq),fun i=>ts (e.symm i).property,?_,
    hit (mem_insert_self _ _),hit (mem_insert_of_mem (mem_insert_self _ _))⟩
  intro k
  obtain ⟨i,eq⟩ := hit (mem_insert_of_mem (mem_insert_of_mem
    (mem_image.mpr ⟨k,mem_univ _,rfl⟩ : pick k∈R)))
  exact ⟨i,by simpa only [Function.comp_apply,eq] using val k⟩

#print axioms keep_six_pair
end Erdos132.ThreeSpokeSampling
