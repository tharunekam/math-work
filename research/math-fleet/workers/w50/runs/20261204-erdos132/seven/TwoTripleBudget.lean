import OMAStatements.S_erdos_132

namespace Erdos132.Seven

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/-- If the only possible d-edges lie internally in either of two triples,
the two triples contribute at most six unordered pairs in total. No
disjointness assumption is needed on the triples or their distinguished site. -/
theorem two_triple_budget
    (A T E : Finset (EuclideanSpace ℝ (Fin 2))) (o : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (cover : A = insert o (T ∪ E)) (hT : T.card = 3) (hE : E.card = 3)
    (cross : ∀ x ∈ T, ∀ y ∈ E, x ≠ y → dist x y ≠ d)
    (center : ∀ x ∈ A, x ≠ o → dist o x ≠ d) :
    pairMultiplicity A d ≤ 6 := by
  classical
  have sub : A.offDiag.filter (fun z => dist z.1 z.2 = d) ⊆ T.offDiag ∪ E.offDiag := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hxy,hd⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    have hxo : x ≠ o := by
      rintro rfl
      exact center y hy ne.symm hd
    have hyo : y ≠ o := by
      rintro rfl
      exact center x hx ne ((dist_comm _ _).trans hd)
    rw [cover] at hx hy
    have hx' := mem_union.mp ((mem_insert.mp hx).resolve_left hxo)
    have hy' := mem_union.mp ((mem_insert.mp hy).resolve_left hyo)
    rcases hx' with xt | xe <;> rcases hy' with yt | ye
    · exact mem_union_left _ (mem_offDiag.mpr ⟨xt,yt,ne⟩)
    · exact (cross x xt y ye ne hd).elim
    · exact (cross y yt x xe ne.symm ((dist_comm y x).trans hd)).elim
    · exact mem_union_right _ (mem_offDiag.mpr ⟨xe,ye,ne⟩)
  have total := (card_le_card sub).trans (card_union_le T.offDiag E.offDiag)
  rw [offDiag_card,offDiag_card,hT,hE] at total
  unfold pairMultiplicity
  omega

end Erdos132.Seven

#print axioms Erdos132.Seven.two_triple_budget
