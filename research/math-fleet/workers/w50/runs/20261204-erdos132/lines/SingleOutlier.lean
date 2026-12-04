import CollinearRare
import LineOutliers

namespace Erdos132.LineOutliers
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem all_rare_one_outlier (A B : Finset Point) (sub : B ⊆ A)
    (hc : Collinear ℝ (B : Set Point)) (hne : B.Nonempty) (ht : (A \ B).card ≤ 1) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d h
  obtain ⟨⟨x,y⟩,hxy,hd⟩ := mem_image.mp h
  have original : d ∈ A.offDiag.image (fun p => dist p.1 p.2) := mem_image.mpr ⟨(x,y),hxy,hd⟩
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  have low : 1 < (edges A d).card := by
    apply one_lt_card.mpr
    exact ⟨(x,y),mem_filter.mpr ⟨hxy,hd⟩,(y,x),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,ne.symm⟩,(dist_comm y x).trans hd⟩,
      fun eq => ne (congrArg Prod.fst eq)⟩
  have cap := line_outlier_edges A B hc d
  have core : (edges B d).card ≤ 2*(B.card-1) :=
    Erdos132.CollinearRare.ordered_edges_le_twice_pred B hc d
  have mixed : (edges (A \ B) d).card ≤ (A \ B).offDiag.card := card_filter_le _ _
  have om : (A \ B).offDiag.card = 0 := by
    rw [offDiag_card]
    have cases : (A \ B).card = 0 ∨ (A \ B).card = 1 := by omega
    rcases cases with z|o <;> simp [*]
  have bpos := card_pos.mpr hne
  have size := card_sdiff_add_card_eq_card sub
  have pos : 1 ≤ (edges A d).card/2 := by omega
  have hi : (edges A d).card/2 ≤ A.card := by omega
  exact mem_filter.mpr ⟨original,pos,hi⟩

#print axioms all_rare_one_outlier
end Erdos132.LineOutliers

#print axioms Erdos132.LineOutliers.all_rare_one_outlier
