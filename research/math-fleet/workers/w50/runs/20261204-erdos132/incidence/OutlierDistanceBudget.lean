import CollinearRare

namespace Erdos132.OutlierDistanceBudget

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- If all edges of a family of labels avoid the core's internal pairs,
and every outside pin has at most t core neighbors at each label, then
every abundant label must spend the remaining multiplicity in outside pairs. -/
theorem outlier_budget (A B : Finset Plane) (L : Finset ℝ) (t : ℕ)
    (realized : L ⊆ A.offDiag.image (fun e => dist e.1 e.2))
    (avoid : ∀ d ∈ L, ∀ x ∈ B, ∀ y ∈ B, dist x y≠d)
    (pins : ∀ d ∈ L, ∀ x ∈ A \ B, (B.filter (fun y => dist x y=d)).card≤t) :
    2*(A.card+1-t*(A \ B).card)*(L.card-(rareDistances A).card) ≤
      (A \ B).card*((A \ B).card-1) := by
  classical
  let C := A \ B
  let R := rareDistances A
  let F := L.filter (fun d => A.card<pairMultiplicity A d)
  let c (d : ℝ) := (C.offDiag.filter (fun p => dist p.1 p.2=d)).card
  have spent (d : ℝ) (hd : d ∈ F) : 2*(A.card+1-t*C.card)≤c d := by
    obtain ⟨hl,freq⟩ := mem_filter.mp hd
    let X := C.biUnion fun x => (B.filter (fun y => dist x y=d)).image (fun y => (x,y))
    have xb : X.card≤t*C.card := calc
      X.card ≤ ∑ x ∈ C, ((B.filter (fun y => dist x y=d)).image (fun y => (x,y))).card :=
        card_biUnion_le
      _ ≤ ∑ _x ∈ C, t := sum_le_sum (fun x hx => card_image_le.trans (pins d hl x hx))
      _ = t*C.card := by simp [Nat.mul_comm]
    let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
    let Y := C.offDiag.filter (fun p => dist p.1 p.2=d)
    have hX (x : Plane) (hx : x ∈ C) (y : Plane) (hy : y ∈ B) (eq : dist x y=d) :
        (x,y) ∈ X := mem_biUnion.mpr
          ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq⟩,rfl⟩⟩
    have cover : E ⊆ (Y ∪ X) ∪ X.image Prod.swap := by
      rintro ⟨x,y⟩ h
      obtain ⟨hm,he⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hm
      by_cases hxb : x ∈ B
      · by_cases hyb : y ∈ B
        · exact False.elim (avoid d hl x hxb y hyb he)
        · exact mem_union_right _ (mem_image.mpr
            ⟨(y,x),hX y (mem_sdiff.mpr ⟨hy,hyb⟩) x hxb ((dist_comm y x).trans he),rfl⟩)
      · have hxc : x ∈ C := mem_sdiff.mpr ⟨hx,hxb⟩
        by_cases hyb : y ∈ B
        · exact mem_union_left _ (mem_union_right _ (hX x hxc y hyb he))
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨mem_offDiag.mpr ⟨hxc,mem_sdiff.mpr ⟨hy,hyb⟩,ne⟩,he⟩))
    have outer := (card_le_card cover).trans (card_union_le _ _)
    have inner := card_union_le Y X
    have swap : (X.image Prod.swap).card≤X.card := card_image_le
    change A.card<E.card/2 at freq
    change 2*(A.card+1-t*C.card)≤Y.card
    omega
  have part : L.card≤F.card+R.card := by
    let M := L.filter (fun d => ¬A.card<pairMultiplicity A d)
    have inc : M ⊆ R := by
      intro d hd
      obtain ⟨hl,low⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨realized hl,CollinearRare.realized_pos (realized hl),Nat.le_of_not_gt low⟩
    have eq : F.card+M.card=L.card :=
      card_filter_add_card_filter_not (s := L) (fun d => A.card<pairMultiplicity A d)
    have bound := card_le_card inc
    omega
  let D := F ∪ C.offDiag.image (fun e => dist e.1 e.2)
  calc
    2*(A.card+1-t*C.card)*(L.card-R.card) ≤ 2*(A.card+1-t*C.card)*F.card :=
      Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _d ∈ F, 2*(A.card+1-t*C.card) := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ F, c d := sum_le_sum spent
    _ ≤ ∑ d ∈ D, c d := sum_le_sum_of_subset (show F ⊆ D from subset_union_left)
    _ = C.offDiag.card := (card_eq_sum_card_fiberwise (fun e he =>
      mem_union_right F (mem_image_of_mem (fun z : Plane × Plane => dist z.1 z.2) he))).symm
    _ = C.card*(C.card-1) := by rw [offDiag_card,Nat.mul_sub]; simp

end Erdos132.OutlierDistanceBudget

#print axioms Erdos132.OutlierDistanceBudget.outlier_budget
