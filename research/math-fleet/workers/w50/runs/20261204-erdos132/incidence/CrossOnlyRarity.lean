import Mathlib

namespace Erdos132.CrossOnlyRarity
open Finset
open scoped Classical

/-- If U hits every edge of a symmetric relation and all its rows contain
at most k sites, the ordered count of edges on A is at most 2k|U|.
Internal edges of U are permitted. No diagonal pair is counted. -/
theorem ordered_relation {α : Type*} [DecidableEq α] (A U : Finset α)
    (R : α→α→Prop) [DecidableRel R] (symmetric : ∀x y,R x y→R y x)
    (cover : ∀x∈A,∀y∈A,x≠y→R x y→x∈U ∨ y∈U)
    (k : ℕ) (row : ∀u∈U,((A.erase u).filter (fun v => R u v)).card≤k) :
    (A.offDiag.filter (fun p => R p.1 p.2)).card≤2*k*U.card := by
  classical
  let E := A.offDiag.filter (fun p => R p.1 p.2)
  let T := E.filter (fun p => p.1∈U)
  have eFacts (p : α×α) (hp : p∈E) : p.1∈A ∧ p.2∈A ∧ p.1≠p.2 ∧ R p.1 p.2 := by
    obtain ⟨off,h⟩ := mem_filter.mp hp
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp off
    exact ⟨x,y,ne,h⟩
  have maps (p : α×α) (hp : p∈T) : p.1∈U := (mem_filter.mp hp).2
  have cap (u : α) (hu : u∈U) : (T.filter (fun p => p.1=u)).card≤k := by
    apply le_trans _ (row u hu)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨inside,equal⟩ := mem_filter.mp hp
      obtain ⟨_,hy,ne,hit⟩ := eFacts p (mem_filter.mp inside).1
      rw [←equal]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hy⟩,hit⟩
    · intro p hp q hq eq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have one : T.card≤k*U.card := card_le_mul_card_image_of_maps_to maps k cap
  have sub : E⊆T∪T.image Prod.swap := by
    intro e he
    obtain ⟨hx,hy,ne,hit⟩ := eFacts e he
    rcases cover e.1 hx e.2 hy ne hit with l|r
    · exact mem_union_left _ (mem_filter.mpr ⟨he,l⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨(e.2,e.1),mem_filter.mpr ⟨?_,r⟩,?_⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,ne.symm⟩,symmetric _ _ hit⟩
      · exact Prod.ext rfl rfl
  calc
    _≤(T∪T.image Prod.swap).card := card_le_card sub
    _≤T.card+(T.image Prod.swap).card := card_union_le _ _
    _≤T.card+T.card := Nat.add_le_add_left card_image_le _
    _≤k*U.card+k*U.card := Nat.add_le_add one one
    _=2*k*U.card := by ring

/-- A cross-only physical length with at most two realizations from
each selected site has at most 4|U| ordered and 2|U| unordered pairs. -/
theorem distance {α : Type*} [PseudoMetricSpace α] [DecidableEq α] (A U : Finset α) (d : ℝ)
    (cover : ∀x∈A,∀y∈A,x≠y→dist x y=d→x∈U ∨ y∈U)
    (row : ∀u∈U,((A.erase u).filter (fun v => dist u v=d)).card≤2) :
    (A.offDiag.filter (fun p => dist p.1 p.2=d)).card≤4*U.card ∧
    (A.offDiag.filter (fun p => dist p.1 p.2=d)).card/2≤2*U.card := by
  classical
  have bound : (A.offDiag.filter (fun p => dist p.1 p.2=d)).card≤4*U.card :=
    ordered_relation A U (fun x y => dist x y=d)
      (fun x y eq => (dist_comm y x).trans eq) cover 2 row
  exact ⟨bound,by omega⟩

end Erdos132.CrossOnlyRarity
#print axioms Erdos132.CrossOnlyRarity.ordered_relation
#print axioms Erdos132.CrossOnlyRarity.distance
