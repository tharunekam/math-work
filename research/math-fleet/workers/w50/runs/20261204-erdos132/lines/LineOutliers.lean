module

public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

public section

namespace Erdos132.LineOutliers

open Finset EuclideanGeometry
open scoped Classical

abbrev Point := EuclideanSpace ℝ (Fin 2)

@[expose] noncomputable def edges (A : Finset Point) (d : ℝ) : Finset (Point × Point) :=
  A.offDiag.filter fun p => dist p.1 p.2 = d

/-- A circle centered anywhere in the plane cuts a collinear sample in at most two points. -/
theorem line_fiber (B : Finset Point) (hB : Collinear ℝ (B : Set Point)) (x : Point) (d : ℝ) :
    (B.filter (fun y => dist x y = d)).card ≤ 2 := by
  classical
  let F := B.filter (fun y => dist x y = d)
  change F.card ≤ 2
  by_cases small : F.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (by omega : 1 < F.card)
  rcases mem_filter.mp hp with ⟨hpB,hpd⟩
  rcases mem_filter.mp hq with ⟨hqB,_⟩
  let S : Sphere Point := ⟨x,d⟩
  have pm : p ∈ S := by simpa [S, mem_sphere, dist_comm] using hpd
  apply le_trans (card_le_card (t := {p, S.secondInter p (q -ᵥ p)}) ?_) card_le_two
  intro y hy
  obtain ⟨hyB,hyd⟩ := mem_filter.mp hy
  have line := hB.mem_affineSpan_of_mem_of_ne hpB hqB hyB hpq
  have hyS : y ∈ S := by simpa [S, mem_sphere, dist_comm] using hyd
  simpa only [mem_insert, mem_singleton] using
    (S.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair pm line).2 hyS

/-- Separate the pairs internal to the sample, internal to the outliers, and crossing the cut.
Each outlier accounts for at most four ordered crossing pairs of any one length. -/
theorem line_outlier_edges (A B : Finset Point) (hB : Collinear ℝ (B : Set Point)) (d : ℝ) :
    (edges A d).card ≤ (edges B d).card + 4*(A \ B).card + (edges (A \ B) d).card := by
  classical
  let O := A \ B
  let F := fun x : Point => B.filter (fun y => dist x y = d)
  let M := O.biUnion (fun x => (F x).image (fun y => (x,y)))
  have m : M.card ≤ 2*O.card := calc
    M.card ≤ ∑ x ∈ O, ((F x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _x ∈ O, 2 := sum_le_sum (fun x _ => card_image_le.trans (line_fiber B hB x d))
    _ = 2*O.card := by simp [Nat.mul_comm]
  have cover : edges A d ⊆ ((edges B d ∪ M) ∪ M.image Prod.swap) ∪ edges O d := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    by_cases xb : x ∈ B <;> by_cases yb : y ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_offDiag.mpr ⟨xb,yb,hn⟩,hd⟩)))
    · apply mem_union_left _ (mem_union_right _ (mem_image.mpr ?_))
      refine ⟨(y,x), mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,yb⟩,mem_image.mpr ⟨x,?_,rfl⟩⟩,rfl⟩
      exact mem_filter.mpr ⟨xb, (dist_comm y x).trans hd⟩
    · apply mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ?_)))
      exact ⟨x,mem_sdiff.mpr ⟨hx,xb⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨yb,hd⟩,rfl⟩⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_sdiff.mpr ⟨hx,xb⟩,mem_sdiff.mpr ⟨hy,yb⟩,hn⟩,hd⟩)
  have a := (card_le_card cover).trans (card_union_le _ _)
  have b := card_union_le (edges B d ∪ M) (M.image Prod.swap)
  have c := card_union_le (edges B d) M
  have s : (M.image Prod.swap).card ≤ M.card := card_image_le
  change (edges A d).card ≤ (edges B d).card + 4*O.card + (edges O d).card
  omega

end Erdos132.LineOutliers

#print axioms Erdos132.LineOutliers.line_fiber

#print axioms Erdos132.LineOutliers.line_outlier_edges
