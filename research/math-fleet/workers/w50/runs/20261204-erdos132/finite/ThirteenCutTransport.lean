import ThirteenCutCore
import ScarceColourCover

namespace Erdos132.ThirteenCuts

open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)

/-- A certificate for an indexed distance word gives an actual ten-point
six-distance subset of any Euclidean realization of that word. There is no
injectivity condition on the seven lengths. -/
theorem realized_cut (q : Cut) (good : Good q) (f : Vertex ↪ Plane) (length : ℕ → ℝ)
    (metric : ∀ i j : Vertex, i<j → dist (f i) (f j)=length (colour q.word i j)) :
    ∃ B ⊆ univ.map f, B.card=10 ∧ (spectrum B).card≤6 := by
  classical
  let B := (sites q).map f
  let palette := (range 7).erase q.missing
  obtain ⟨ten,small,absent⟩ := good
  have set_size : palette.card=6 := by
    change ((range 7).erase q.missing).card=6
    rw [card_erase_of_mem (mem_range.mpr small),card_range]
  have inside : B ⊆ univ.map f := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have oriented {i j : Vertex} (hi : i∈sites q) (hj : j∈sites q) (lt : i<j) :
      dist (f i) (f j) ∈ palette.image length := by
    obtain ⟨bound,diff⟩ := absent i j hi hj lt
    exact mem_image.mpr ⟨_,mem_erase.mpr ⟨diff,mem_range.mpr bound⟩,(metric i j lt).symm⟩
  have cover : spectrum B ⊆ palette.image length := by
    intro z hz
    obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    rcases lt_or_gt_of_ne (fun e => ne (congrArg f e)) with lt|gt
    · exact oriented hi hj lt
    · rw [dist_comm]
      exact oriented hj hi gt
  exact ⟨B,inside,by simpa only [B,card_map] using ten,
    (card_le_card cover).trans (card_image_le.trans set_size.le)⟩

end Erdos132.ThirteenCuts
#print axioms Erdos132.ThirteenCuts.realized_cut
