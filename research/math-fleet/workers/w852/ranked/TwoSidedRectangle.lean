import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Finset.Image

/-! Obtaining a full two-sided rectangle by two applications of one-sided thinning. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Thin first in one direction, then inside the surviving two sets in the
other direction. Full cardinality and all earlier exclusions are preserved. -/
theorem two_sided_rectangle_of_one_sided
    (thin : ∀ {U W : Type} (nbr : U → Finset W), ℵ₀ < #U → ℵ₀ < #W →
      ∃ A : Set U, ∃ B : Set W, #U ≤ #A ∧ #W ≤ #B ∧
        ∀ u ∈ A, ∀ w ∈ B, w ∉ nbr u)
    {X Y : Type}
    (right : X → Finset Y) (left : Y → Finset X) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y := by
  classical
  obtain ⟨A, B, hA, hB, avoids⟩ := thin right hx hy
  let rev (y : B) : Finset A := (left y.val).subtype (· ∈ A)
  obtain ⟨C, D, hC, hD, revAvoids⟩ :=
    thin rev (hy.trans_le hB) (hx.trans_le hA)
  let Ax : Set X := Subtype.val '' D
  let By : Set Y := Subtype.val '' C
  have sizeX : #X ≤ #Ax := (hA.trans hD).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  have sizeY : #Y ≤ #By := (hB.trans hC).trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm
  refine ⟨Ax, By, sizeX, sizeY, ?_⟩
  rintro _ ⟨x, hxd, rfl⟩ _ ⟨y, hyc, rfl⟩
  exact ⟨avoids x.val x.property y.val y.property,
    fun hit => revAvoids y hyc x hxd (Finset.mem_subtype.mpr hit)⟩

end OrdinalRay

#print axioms OrdinalRay.two_sided_rectangle_of_one_sided
