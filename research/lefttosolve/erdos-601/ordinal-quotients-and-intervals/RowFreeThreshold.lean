import RowFreeFamilies

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Exact threshold for a full-cardinality independent family of whole rows in
every rayless graph on the prescribed product, including empty and singleton
index types. At the successor itself a complete row interaction is realizable. -/
theorem full_noninteracting_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∀ G : SimpleGraph (I ×ₗ V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (rowInteraction G).IsIndepSet S) ↔
    #I ≤ 1 ∨ Order.succ (#V) < #I := by
  classical
  constructor
  · intro force
    by_cases big : Order.succ (#V) < #I
    · exact Or.inr big
    left
    obtain ⟨G, rayless, cross⟩ := (rayless_complete_rows_iff (I := I) infinite).2
      (le_of_not_gt big)
    obtain ⟨S, full, independent⟩ := force G rayless
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    exact independent hi hj ne ⟨ne, cross i j ne⟩
  · rintro (tiny | big) G rayless
    · have small : #(Set.univ : Set I) ≤ 1 := by simpa using tiny
      have sub := Cardinal.mk_le_one_iff_set_subsingleton.mp small
      exact ⟨Set.univ, Cardinal.mk_univ, fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · obtain ⟨S, _, full, independent⟩ := noninteracting_rows_above_successor
        infinite le_rfl G rayless Set.univ (by simpa using big)
      exact ⟨S, by simpa using full, independent⟩

end OrdinalRay

#print axioms OrdinalRay.full_noninteracting_rows_iff
