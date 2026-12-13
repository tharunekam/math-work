import HajnalBoundedFreeSet
import CompleteRowInteractions

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Above the successor of the infinite row width, every prescribed family
contains its full cardinality of pairwise noninteracting rows. The prescribed
family may have singular cardinality of arbitrarily small cofinality. -/
theorem noninteracting_rows_above_successor {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) (J : Set I) (big : Order.succ κ < #J) :
    ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S := by
  classical
  obtain ⟨T, small, cover⟩ := row_interaction_small_lists infinite width G rayless
  let O := (#J).ord.ToType
  have cardO : #O = #J := by simp [O]
  let e : O ≃ J := (Cardinal.eq.mp cardO).some
  let q : O ↪ I := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let F (x : O) : Set O := q ⁻¹' T (q x)
  have narrow (x : O) : #(F x) ≤ κ := by
    let t : F x ↪ T (q x) := ⟨fun y => ⟨q y.val, y.property⟩,
      fun a b h => Subtype.ext (q.injective (congrArg (fun z : T (q x) => z.val) h))⟩
    exact (Cardinal.mk_le_of_injective t.injective).trans (small _)
  obtain ⟨A, full, free⟩ := hajnal_free_set_bounded κ (#J) infinite big cardO.ge F narrow
  have sub : q '' A ⊆ J := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  refine ⟨q '' A, sub, le_antisymm (Cardinal.mk_le_mk_of_subset sub)
    (full.trans_eq (Cardinal.mk_image_eq q.injective).symm), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ distinct edge
  have ne : x ≠ y := fun h => distinct (congrArg q h)
  rcases cover _ _ edge with h | h
  · exact free x hx y hy ne h
  · exact free y hy x hx ne.symm h

end OrdinalRay

#print axioms OrdinalRay.noninteracting_rows_above_successor
