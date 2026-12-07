import Mathlib

namespace Erdos132.HereditaryEdgeBudget
open Finset
open scoped Classical

noncomputable def cut {α : Type*} [DecidableEq α] (H W : Finset α)
    (R : α→α→Prop) : Finset (α×α) := (H×ˢW).filter (fun p=>R p.1 p.2)

private theorem cut_card {α : Type*} [DecidableEq α] (H W : Finset α) (R : α→α→Prop) :
    (cut H W R).card=∑x∈H,(W.filter (R x)).card := by
  classical
  let row (x : α) := ({x}:Finset α) ×ˢ W.filter (R x)
  have disj : (↑H : Set α).PairwiseDisjoint row := by
    intro x _ y _ xy
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact xy ((mem_singleton.mp (mem_product.mp h₁).1).symm.trans
      (mem_singleton.mp (mem_product.mp h₂).1))
  have eq : cut H W R=H.biUnion row := by
    ext p
    constructor
    · intro hp
      obtain ⟨prod,rel⟩ := mem_filter.mp hp
      obtain ⟨x,y⟩ := mem_product.mp prod
      exact mem_biUnion.mpr ⟨p.1,x,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨y,rel⟩⟩⟩
    · intro hp
      obtain ⟨x,hx,inside⟩ := mem_biUnion.mp hp
      obtain ⟨first,hit⟩ := mem_product.mp inside
      have eq := mem_singleton.mp first
      obtain ⟨second,rel⟩ := mem_filter.mp hit
      exact mem_filter.mpr ⟨mem_product.mpr ⟨eq.symm ▸ hx,second⟩,eq.symm ▸ rel⟩
  rw [eq,card_biUnion disj]
  simp [row]

private theorem cut_swap {α : Type*} [DecidableEq α] (H W : Finset α) (R : α→α→Prop)
    (sym : ∀x y,R x y→R y x) : (cut H W R).card=(cut W H R).card := by
  classical
  have eq : (cut H W R).image Prod.swap=cut W H R := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨ins,rel⟩ := mem_filter.mp hq
      obtain ⟨hx,hy⟩ := mem_product.mp ins
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,sym _ _ rel⟩
    · intro hp
      obtain ⟨ins,rel⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp ins
      exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,sym _ _ rel⟩,rfl⟩
  have card := congrArg Finset.card eq
  have inj : Function.Injective (Prod.swap : α×α→α×α) := by
    intro p q eq
    exact congrArg Prod.swap eq
  rwa [card_image_of_injective _ inj] at card

/-- For a symmetric relation with hereditary ordered-edge bound 2λ times
the number of sites, the total excess of H→W incidences past λ per site
is at most λ times the number of centres. -/
theorem excess {α : Type*} [DecidableEq α] (A W : Finset α) (sub : W⊆A)
    (R : α→α→Prop) (sym : ∀x y,R x y→R y x) (k : ℕ)
    (budget : ∀U⊆A,(cut U U R).card≤2*k*U.card) :
    (∑x∈A,((W.filter (R x)).card-k))≤k*W.card := by
  classical
  let n (x : α) := (W.filter (R x)).card
  let H := A.filter (fun x=>k<n x)
  have inA : H⊆A := filter_subset _ _
  have usub : cut H W R ∪ cut W H R ⊆ cut (H∪W) (H∪W) R := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨u,rel⟩ := mem_filter.mp h
      obtain ⟨x,y⟩ := mem_product.mp u
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ x,mem_union_right _ y⟩,rel⟩
    · obtain ⟨u,rel⟩ := mem_filter.mp h
      obtain ⟨x,y⟩ := mem_product.mp u
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_right _ x,mem_union_left _ y⟩,rel⟩
  have isub : cut H W R ∩ cut W H R ⊆ cut (H∩W) (H∩W) R := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    obtain ⟨p₁,rel⟩ := mem_filter.mp h₁
    obtain ⟨x₁,y₁⟩ := mem_product.mp p₁
    obtain ⟨x₂,y₂⟩ := mem_product.mp (mem_filter.mp h₂).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨x₁,x₂⟩,mem_inter.mpr ⟨y₂,y₁⟩⟩,rel⟩
  have both := ((card_le_card usub).trans (budget _ (union_subset inA sub)))
  have common := ((card_le_card isub).trans (budget _ (fun _ hx=>inA (mem_inter.mp hx).1)))
  have inequality := Nat.add_le_add both common
  rw [Finset.card_union_add_card_inter,←cut_swap H W R sym,←Nat.mul_add,
    Finset.card_union_add_card_inter,cut_card] at inequality
  change (∑x∈H,n x)+(∑x∈H,n x)≤2*k*(H.card+W.card) at inequality
  have split : (∑x∈H,n x)=H.card*k+∑x∈H,(n x-k) := by
    calc
      _=∑x∈H,(k+(n x-k)) := sum_congr rfl (fun x hx=>by have h := (mem_filter.mp hx).2; omega)
      _=_ := by rw [sum_add_distrib]; simp
  have eq : (∑x∈A,(n x-k))=∑x∈H,(n x-k) := by
    symm
    apply sum_subset inA
    intro x hx no
    have small : n x≤k := by
      by_contra! gt
      exact no (mem_filter.mpr ⟨hx,gt⟩)
    exact Nat.sub_eq_zero_of_le small
  rw [split] at inequality
  change (∑x∈A,(n x-k))≤_
  rw [eq]
  nlinarith only [inequality]

end Erdos132.HereditaryEdgeBudget
#print axioms Erdos132.HereditaryEdgeBudget.excess
