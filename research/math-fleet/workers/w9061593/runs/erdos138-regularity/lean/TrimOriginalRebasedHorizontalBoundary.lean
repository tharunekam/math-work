import InheritedRectangleBoundaryLoss

open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- The second-stage prime is only used horizontally. Remove the two
horizontal boundary strips and the true paired-cover exceptional sites.
Every surviving original point keeps its own height, and the strip
loss is exactly bounded by twice the drift times the actual height. -/
theorem trim_original_rebased_horizontal_boundary {W H : ℕ}
    (A E : Finset (Fin W × Fin H)) (R : ℕ) :
    ∃ S : Finset (Fin W × Fin H), S ⊆ A \ E ∧
      (∀ z ∈ S, R≤z.1.val ∧ z.1.val+R<W) ∧
      A.card≤S.card+E.card+2*R*H := by
  classical
  let survivors := A \ E
  let boundary := univ.filter (fun x : Fin W => x.val<R ∨ W≤x.val+R)
  let bad := survivors.filter (fun z => z.1 ∈ boundary)
  let S := survivors \ bad
  have bsub : bad ⊆ boundary.product (univ : Finset (Fin H)) := by
    intro z hz
    exact mem_product.mpr ⟨(mem_filter.mp hz).2,mem_univ _⟩
  have bcount : bad.card≤2*R*H := calc
    _ ≤ (boundary.product (univ : Finset (Fin H))).card := card_le_card bsub
    _ = boundary.card*H := by simp only [card_product,card_univ,Fintype.card_fin]
    _ ≤ _ := Nat.mul_le_mul_right H (OMA.OriginalChartCover.ordinary_boundary_strip_card W R)
  have split : S.card+bad.card=survivors.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have orig : A ⊆ survivors ∪ E := by
    intro z hz
    by_cases e : z ∈ E
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,e⟩)
  have total := (card_le_card orig).trans (card_union_le _ _)
  refine ⟨S,sdiff_subset,?_,by omega⟩
  intro z hz
  obtain ⟨inside,outside⟩ := mem_sdiff.mp hz
  have clean : z.1 ∉ boundary := fun fail => outside (mem_filter.mpr ⟨inside,fail⟩)
  have cond : ¬(z.1.val<R ∨ W≤z.1.val+R) := fun issue => clean (mem_filter.mpr ⟨mem_univ _,issue⟩)
  omega

end E138Regularity.PhysicalProbeSampling
