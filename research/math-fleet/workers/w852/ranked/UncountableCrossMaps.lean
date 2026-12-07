import FiniteRightPartitions
import Mathlib.Data.Finset.Image

/-! Empty full rectangles for two finite-valued maps between uncountable vertex sets. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Thin first in one direction, then inside the surviving two sets in the
other direction. Full cardinality and all earlier exclusions are preserved. -/
theorem rectangle_between_uncountable_finite_maps {X Y : Type}
    (right : X → Finset Y) (left : Y → Finset X) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y := by
  classical
  obtain ⟨A, B, hA, hB, avoids⟩ := one_sided_rectangle_between_uncountable_sets right hx hy
  let rev (y : B) : Finset A := (left y.val).subtype (· ∈ A)
  obtain ⟨C, D, hC, hD, revAvoids⟩ :=
    one_sided_rectangle_between_uncountable_sets rev (hy.trans_le hB) (hx.trans_le hA)
  let Ax : Set X := Subtype.val '' D
  let By : Set Y := Subtype.val '' C
  have sizeX : #X ≤ #Ax := (hA.trans hD).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  have sizeY : #Y ≤ #By := (hB.trans hC).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  refine ⟨Ax, By, sizeX, sizeY, ?_⟩
  rintro _ ⟨x, hxd, rfl⟩ _ ⟨y, hyc, rfl⟩
  exact ⟨avoids x.val x.property y.val y.property,
    fun hit => revAvoids y hyc x hxd (Finset.mem_subtype.mpr hit)⟩

end OrdinalRay

#print axioms OrdinalRay.rectangle_between_uncountable_finite_maps
