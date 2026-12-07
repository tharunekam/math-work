import RaylessCountableRectangle
import UncountableCrossMaps
import Mathlib.Data.Finset.Sum

/-! Full empty cross rectangles for two infinite blocks as soon as one is uncountable. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- Between two uncountable sides the finite orientation itself suffices. -/
theorem rayless_uncountable_rectangle {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : ℵ₀ < #X) (hy : ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨F, _, covers⟩ :=
    OMA.R_Erdos601_erdos_601_variants_erdos_hajnal_milner_1970_R1.finiteOrientation _ G none
  obtain ⟨A, B, a, b, apart⟩ := rectangle_between_uncountable_finite_maps
    (fun x : X => (F (Sum.inl x)).toRight) (fun y : Y => (F (Sum.inr y)).toLeft) hx hy
  refine ⟨A, B, a, b, ?_⟩
  intro x hA y hB edge
  rcases covers (Sum.inl x) (Sum.inr y) edge with f | g
  · exact (apart x hA y hB).1 (Finset.mem_toRight.mpr f)
  · exact (apart x hA y hB).2 (Finset.mem_toLeft.mpr g)

/-- Relabel the natural-number side by any countably infinite type. -/
theorem rayless_rectangle_at_aleph0 {X Y : Type} (G : SimpleGraph (X ⊕ Y))
    (none : ¬ HasRay G) (hx : ℵ₀ < #X) (hy : #Y = ℵ₀) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  have eq : #ℕ = #Y := by simpa only [Cardinal.mk_nat] using hy.symm
  let e : ℕ ≃ Y := (Cardinal.eq.mp eq).some
  let put : X ⊕ ℕ → X ⊕ Y := Sum.map id e
  have inj : Function.Injective put := Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩
  have nr : ¬ HasRay (G.comap put) := by
    rintro ⟨f, fi, fe⟩
    exact none ⟨fun n => put (f n), inj.comp fi, fe⟩
  obtain ⟨A, B, a, b, apart⟩ := rayless_rectangle_with_countable_side (G.comap put) nr hx
  have many : ℵ₀ ≤ #B := Cardinal.aleph0_le_mk_iff.mpr b.to_subtype
  refine ⟨A, e '' B, a, (hy.le.trans many).trans_eq (Cardinal.mk_image_eq e.injective).symm, ?_⟩
  rintro x hA _ ⟨y, hyB, rfl⟩
  exact apart x hA y hyB

/-- If at least one side is uncountable, every rayless graph on their
disjoint union has a full-cardinality rectangle without an edge across it. -/
theorem rayless_rectangle_for_unequal_or_uncountable_blocks {X Y : Type}
    (G : SimpleGraph (X ⊕ Y)) (none : ¬ HasRay G)
    (hx : ℵ₀ ≤ #X) (hy : ℵ₀ ≤ #Y) (large : ℵ₀ < #X ∨ ℵ₀ < #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  by_cases ux : ℵ₀ < #X
  · by_cases uy : ℵ₀ < #Y
    · exact rayless_uncountable_rectangle G none ux uy
    · exact rayless_rectangle_at_aleph0 G none ux (le_antisymm (le_of_not_gt uy) hy)
  have uy := large.resolve_left ux
  let flip : Y ⊕ X ≃ X ⊕ Y := Equiv.sumComm Y X
  have noFlip : ¬ HasRay (G.comap flip) := by
    rintro ⟨f, fi, fe⟩
    exact none ⟨fun n => flip (f n), flip.injective.comp fi, fe⟩
  obtain ⟨B, A, b, a, apart⟩ := rayless_rectangle_at_aleph0 (G.comap flip) noFlip uy
    (le_antisymm (le_of_not_gt ux) hx)
  exact ⟨A, B, a, b, fun x hA y hB edge => apart y hB x hA edge.symm⟩

end OrdinalRay

#print axioms OrdinalRay.rayless_uncountable_rectangle
#print axioms OrdinalRay.rayless_rectangle_at_aleph0
#print axioms OrdinalRay.rayless_rectangle_for_unequal_or_uncountable_blocks
