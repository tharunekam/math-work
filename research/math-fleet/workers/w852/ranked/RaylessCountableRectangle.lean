import CountableCrossNeighbors
import CanonicalFiniteOrientation
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Full empty rectangles in rayless graphs on an uncountable set and ℕ.
The argument uses the finite orientation in the registered EHM reduction. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- A countable side has only countably many outgoing neighbors in any
finite orientation. Removing all of them makes every remaining left vertex
have an actually finite cross-neighborhood. This works at singular cardinals. -/
theorem rayless_rectangle_with_countable_side {X : Type} (G : SimpleGraph (X ⊕ ℕ))
    (rayless : ¬ HasRay G) (large : ℵ₀ < #X) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨F, _, orient⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G rayless
  let deleted : Set (X ⊕ ℕ) := ⋃ n : ℕ, (F (Sum.inr n) : Set (X ⊕ ℕ))
  have count : deleted.Countable := Set.countable_iUnion fun n =>
    (F (Sum.inr n)).finite_toSet.countable
  let bad : Set X := Sum.inl ⁻¹' deleted
  have few : #bad ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (count.preimage Sum.inl_injective)
  let good := badᶜ
  letI : Infinite X := Cardinal.aleph0_le_mk_iff.mp large.le
  have full : #good = #X := Cardinal.mk_compl_of_infinite bad (few.trans_lt large)
  let insertVertex : good ⊕ ℕ → X ⊕ ℕ := Sum.map Subtype.val id
  have inj : Function.Injective insertVertex := Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have noRay : ¬ HasRay (G.comap insertVertex) := by
    rintro ⟨f, one, consecutive⟩
    exact rayless ⟨fun n => insertVertex (f n), inj.comp one, consecutive⟩
  have finite (x : good) :
      {y : ℕ | (G.comap insertVertex).Adj (Sum.inl x) (Sum.inr y)}.Finite := by
    let candidates : Set ℕ := Sum.inr ⁻¹' (F (Sum.inl x.val) : Set (X ⊕ ℕ))
    have small : candidates.Finite :=
      (F (Sum.inl x.val)).finite_toSet.preimage Sum.inr_injective.injOn
    apply small.subset
    intro y hy
    rcases orient (Sum.inl x.val) (Sum.inr y) hy with forward | reverse
    · exact forward
    · exact False.elim (x.property (Set.mem_iUnion.mpr ⟨y, reverse⟩))
  obtain ⟨C, B, hC, hB, apart⟩ := rectangle_of_finite_left_cross_neighbors
    (G.comap insertVertex) noRay (large.trans_eq full.symm) finite
  refine ⟨Subtype.val '' C, B, ?_, hB, ?_⟩
  · exact (full.ge.trans hC).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  · rintro _ ⟨x, hx, rfl⟩ y hy
    exact apart x hx y hy

end OrdinalRay

#print axioms OrdinalRay.rayless_rectangle_with_countable_side
