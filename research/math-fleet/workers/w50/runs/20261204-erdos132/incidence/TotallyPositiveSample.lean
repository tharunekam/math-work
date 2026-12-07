import TotallyPositiveRealization
import Mathlib.Data.Finset.Card

namespace Erdos132.TotallyPositiveRealization
open Finset Erdos132.PlanarGram

theorem Witness.sample {K : Subfield ℝ} {x : ℝ} (W : Witness K x) (outside : x∉K)
    (B : Finset K) (Q : Finset Plane) (tips : ∀q∈Q,q=W.left ∨ q=W.right) :
    ∃A : Finset Plane,A.card=B.card+Q.card+1 ∧ W.hub∈A ∧ Q⊆A ∧
      (∀q∈Q,sqDist W.hub q=x) ∧ ∀p∈A,∀q∈A,sqDist p q∉K ↔
        (p=W.hub ∧ q∈Q) ∨ (q=W.hub ∧ p∈Q) := by
  classical
  let G := B.image W.axis
  let A := insert W.hub (Q∪G)
  have symm (p q : Plane) : sqDist p q=sqDist q p := by simp only [sqDist,dist_comm p q]
  have no_hub : W.hub∉Q := by
    intro h
    rcases tips _ h with f|s
    · exact W.disjoint.1 f
    · exact W.disjoint.2.1 s
  have no_grid : W.hub∉G := by
    rintro h
    obtain ⟨k,_,eq⟩ := mem_image.mp h
    exact (W.axis_disjoint k).1 eq
  have part : Disjoint Q G := by
    apply disjoint_left.mpr
    intro q hq grid
    obtain ⟨k,_,rfl⟩ := mem_image.mp grid
    rcases tips _ hq with l|r
    · exact (W.axis_disjoint k).2.1 l
    · exact (W.axis_disjoint k).2.2 r
  have hit (q : Plane) (hq : q∈Q) : sqDist W.hub q=x := by
    rcases tips _ hq with rfl|rfl
    · exact W.marked.1
    · exact W.marked.2
  have grid_spoke (p : Plane) (hp : p∈G) : sqDist W.hub p∈K := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    rw [symm]
    exact (W.frozen_spokes k).1
  have to_tip (p q : Plane) (hp : p∈G) (hq : q∈Q) : sqDist p q∈K := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    rcases tips _ hq with rfl|rfl
    · exact (W.frozen_spokes k).2.1
    · exact (W.frozen_spokes k).2.2
  have ordinary (p q : Plane) (hp : p∈Q∪G) (hq : q∈Q∪G) : sqDist p q∈K := by
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · rcases tips _ hp with rfl|rfl <;> rcases tips _ hq with rfl|rfl
      · simpa [sqDist] using K.zero_mem
      · exact W.frozen_tips
      · rw [symm]; exact W.frozen_tips
      · simpa [sqDist] using K.zero_mem
    · rw [symm]
      exact to_tip _ _ hq hp
    · exact to_tip _ _ hp hq
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact W.frozen_axis _ _
  have count : A.card=B.card+Q.card+1 := by
    have h : W.hub∉Q∪G := by simp [no_hub,no_grid]
    have cg : G.card=B.card := card_image_of_injective _ W.injective
    rw [show A=insert W.hub (Q∪G) from rfl,card_insert_of_notMem h,card_union_of_disjoint part,cg]
    omega
  refine ⟨A,count,mem_insert_self ..,fun q hq => mem_insert_of_mem (mem_union_left _ hq),hit,?_⟩
  intro p hp q hq
  constructor
  · intro changed
    rcases mem_insert.mp hp with rfl|near <;> rcases mem_insert.mp hq with rfl|far
    · exact (changed (by simpa [sqDist] using K.zero_mem)).elim
    · rcases mem_union.mp far with t|g
      · exact Or.inl ⟨rfl,t⟩
      · exact (changed (grid_spoke _ g)).elim
    · rcases mem_union.mp near with t|g
      · exact Or.inr ⟨rfl,t⟩
      · exact (changed (by rw [symm]; exact grid_spoke _ g)).elim
    · exact (changed (ordinary _ _ near far)).elim
  · rintro (⟨rfl,t⟩|⟨rfl,t⟩)
    · rwa [hit _ t]
    · rwa [symm,hit _ t]

end Erdos132.TotallyPositiveRealization
#print axioms Erdos132.TotallyPositiveRealization.Witness.sample
