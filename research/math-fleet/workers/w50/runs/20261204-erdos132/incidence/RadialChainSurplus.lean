import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Erdos132.RadialChainSurplus

open Finset
open scoped Classical

/-- An incomparable pair of unmarked shell sizes costs an extra radial
signature. Store each pair once by the ordering of the levels. -/
noncomputable def conflicts {α : Type*} [LinearOrder α] (V : Finset α)
    (marked : Finset α) (size : α → ℕ) : Finset (α × α) :=
  (V ×ˢ V).filter (fun p => p.1<p.2 ∧ p.1∉marked ∧ p.2∉marked ∧
    ¬(size p.1∣size p.2 ∨ size p.2∣size p.1))

/-- The surplus marks and uncovered incomparable pairs pay for removing
enough levels to leave a divisibility chain, retaining repeated shell sizes. -/
theorem remaining_chain {α : Type*} [LinearOrder α] (V marked : Finset α)
    (sub : marked ⊆ V) (size : α → ℕ) :
    ∃ C ⊆ V, (∀ i∈C,∀ j∈C,size i∣size j ∨ size j∣size i) ∧
      V.card ≤ C.card + marked.card + (conflicts V marked size).card := by
  classical
  let E := conflicts V marked size
  let U := marked ∪ E.image Prod.fst
  let C := V \ U
  have blocked : U ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact sub h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (mem_product.mp (mem_filter.mp he).1).1
  have compare {i j : α} (hi : i∈C) (hj : j∈C) (ij : i<j) : size i∣size j ∨ size j∣size i := by
    by_contra missing
    obtain ⟨iv,iu⟩ := mem_sdiff.mp hi
    obtain ⟨jv,ju⟩ := mem_sdiff.mp hj
    have im : i∉marked := fun h => iu (mem_union_left _ h)
    have jm : j∉marked := fun h => ju (mem_union_left _ h)
    have edge : (i,j)∈E := mem_filter.mpr ⟨mem_product.mpr ⟨iv,jv⟩,ij,im,jm,missing⟩
    exact iu (mem_union_right _ (mem_image_of_mem Prod.fst edge))
  refine ⟨C,sdiff_subset,?_,?_⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with lt|eq|gt
    · exact compare hi hj lt
    · subst j
      exact Or.inl (dvd_refl _)
    · exact (compare hj hi gt).symm
  · have partition : C.card+U.card=V.card := card_sdiff_add_card_eq_card blocked
    have bound : U.card ≤ marked.card+E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    change V.card ≤ C.card+marked.card+E.card
    omega

end Erdos132.RadialChainSurplus

#print axioms Erdos132.RadialChainSurplus.remaining_chain
