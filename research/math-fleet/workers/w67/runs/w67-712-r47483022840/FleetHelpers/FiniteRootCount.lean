import Mathlib

namespace FleetHelpers.FiniteRootCount
open Finset

theorem counted {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) (F : Finset β) (inj : Set.InjOn f A) :
    (A.filter (fun x => f x∈F)).card=(F ∩ A.image f).card := by
  have eq : (A.filter (fun x => f x∈F)).image f=F ∩ A.image f := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hx).2,mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩⟩
    · rintro hy
      obtain ⟨hF,src⟩ := mem_inter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp src
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hF⟩,rfl⟩
  have h := congrArg Finset.card eq
  rwa [card_image_of_injOn (fun x hx y hy h => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)] at h

theorem hitUnion {α : Type*} [DecidableEq α] (F A B : Finset α) (dis : Disjoint A B) :
    (F∩(A∪B)).card=(F∩A).card+(F∩B).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact Finset.disjoint_left.mp dis (mem_inter.mp ha).2 (mem_inter.mp hb).2

end FleetHelpers.FiniteRootCount
