import SingularCardinalLayers
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Finset.Preimage

/-! A full empty rectangle for two finite-valued maps between sets of different sizes. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

universe u

/-- A full subset on the left has no crossing edges to the complement of one finite set on the right. -/
theorem finite_right_obstruction {X Y : Type u} (inf : ℵ₀ ≤ #Y)
    (gap : #Y < (#X).ord.cof) (right : X → Finset Y) (left : Y → Finset X) :
    ∃ A : Set X, ∃ t : Finset Y, #X ≤ #A ∧
      ∀ x ∈ A, ∀ y ∉ t, y ∉ right x ∧ x ∉ left y := by
  classical
  letI : Infinite Y := Cardinal.aleph0_le_mk_iff.mp inf
  have less : #Y < #X := gap.trans_le (Cardinal.cof_ord_le _)
  let U : Set X := ⋃ y, (left y : Set X)
  have smallU : #U ≤ #Y := (Cardinal.mk_iUnion_le _).trans
    (Cardinal.mul_le_of_le inf le_rfl
      (ciSup_le' fun y => (Cardinal.finset_card_lt_aleph0 (left y)).le.trans inf))
  let D := (Set.univ : Set X) \ U
  have large : #X ≤ #D := large_after_deletion (#X) (inf.trans less.le)
    Set.univ U (by simp) (smallU.trans_lt less)
  have colors : #(Finset Y) < (#X).ord.cof := by
    rw [Cardinal.mk_finset_of_infinite]
    exact gap
  obtain ⟨t, A, inside, size, same⟩ := Cardinal.infinite_pigeonhole_set
    (s := D) (fun x => right x.val) (#X) large (inf.trans less.le) colors
  refine ⟨A, t, size, ?_⟩
  intro x hx y hy
  have label : right x = t := same hx
  refine ⟨fun hit => hy (label ▸ hit), ?_⟩
  intro hit
  exact (inside hx).2 (Set.mem_iUnion.mpr ⟨y,hit⟩)

/-- If the smaller infinite side has cardinality below the cofinality of the larger
one, finite directed neighborhoods in either direction leave a full empty rectangle. -/
theorem full_rectangle_of_finite_maps {X Y : Type u} (inf : ℵ₀ ≤ #Y)
    (gap : #Y < (#X).ord.cof) (right : X → Finset Y) (left : Y → Finset X) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ right x ∧ x ∉ left y := by
  obtain ⟨A, t, size, avoid⟩ := finite_right_obstruction inf gap right left
  let B := (Set.univ : Set Y) \ (t : Set Y)
  have largeB : #Y ≤ #B := large_after_deletion (#Y) inf Set.univ (t : Set Y)
    (by simp) ((Cardinal.finset_card_lt_aleph0 t).trans_le inf)
  exact ⟨A, B, size, largeB, fun x hx y hy => avoid x hx y hy.2⟩

/-- Apply the rectangle to an orientation on a disjoint union. Every crossing edge
must be seen by at least one endpoint. The two sides may have internal edges. -/
theorem cofinite_right_of_finite_orientation {X Y : Type u} (inf : ℵ₀ ≤ #Y)
    (gap : #Y < (#X).ord.cof) (edge : X → Y → Prop)
    (F : X ⊕ Y → Finset (X ⊕ Y))
    (cover : ∀ x y, edge x y → Sum.inr y ∈ F (Sum.inl x) ∨ Sum.inl x ∈ F (Sum.inr y)) :
    ∃ A : Set X, ∃ t : Finset Y, #X ≤ #A ∧ ∀ x ∈ A, ∀ y ∉ t, ¬ edge x y := by
  classical
  let right (x : X) : Finset Y := (F (Sum.inl x)).preimage Sum.inr Sum.inr_injective.injOn
  let left (y : Y) : Finset X := (F (Sum.inr y)).preimage Sum.inl Sum.inl_injective.injOn
  obtain ⟨A, t, a, free⟩ := finite_right_obstruction inf gap right left
  refine ⟨A, t, a, ?_⟩
  intro x hx y hy h
  rcases cover x y h with h | h
  · exact (free x hx y hy).1 (by simpa [right] using h)
  · exact (free x hx y hy).2 (by simpa [left] using h)

/-- Apply the rectangle to an orientation on a disjoint union. Every crossing edge
must be seen by at least one endpoint. The two sides may have internal edges. -/
theorem full_rectangle_of_finite_orientation {X Y : Type u} (inf : ℵ₀ ≤ #Y)
    (gap : #Y < (#X).ord.cof) (edge : X → Y → Prop)
    (F : X ⊕ Y → Finset (X ⊕ Y))
    (cover : ∀ x y, edge x y → Sum.inr y ∈ F (Sum.inl x) ∨ Sum.inl x ∈ F (Sum.inr y)) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ edge x y := by
  obtain ⟨A, t, size, apart⟩ := cofinite_right_of_finite_orientation inf gap edge F cover
  let B := (Set.univ : Set Y) \ (t : Set Y)
  have largeB : #Y ≤ #B := large_after_deletion (#Y) inf Set.univ (t : Set Y)
    (by simp) ((Cardinal.finset_card_lt_aleph0 t).trans_le inf)
  exact ⟨A, B, size, largeB, fun x hx y hy => apart x hx y hy.2⟩

end OrdinalRay

#print axioms OrdinalRay.finite_right_obstruction
#print axioms OrdinalRay.full_rectangle_of_finite_maps
#print axioms OrdinalRay.cofinite_right_of_finite_orientation
#print axioms OrdinalRay.full_rectangle_of_finite_orientation
