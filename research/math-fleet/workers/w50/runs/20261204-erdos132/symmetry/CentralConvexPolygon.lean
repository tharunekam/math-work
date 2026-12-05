import Altman93
import CentralAbout
import Mathlib.Analysis.Convex.Independent

namespace Erdos132.CentralSaturation

open Erdos132.PlanarGram Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem center_not_vertex (A : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (convex : ConvexIndependent ℝ (Subtype.val : A → Plane)) (large : 1 < A.card) : o ∉ A := by
  intro ho
  obtain ⟨x,hx,diff⟩ := Finset.exists_mem_ne large o
  let y := o+o-x
  have hy : y ∈ A := symm x hx
  have yn : y ≠ o := by
    intro eq
    have rel : o+o = o+x := sub_eq_iff_eq_add.mp eq
    exact diff (add_left_cancel rel).symm
  let S : Set Plane := (A : Set Plane) \ {o}
  have xs : x ∈ S := ⟨hx,diff⟩
  have ys : y ∈ S := ⟨hy,yn⟩
  have mid : midpoint ℝ x y = o := by
    rw [midpoint_eq_iff]
    change (o-x)+o = o+o-x
    abel
  have mem := (convex_convexHull ℝ S).midpoint_mem
    (subset_convexHull ℝ S xs) (subset_convexHull ℝ S ys)
  rw [mid] at mem
  exact (convexIndependent_set_iff_notMem_convexHull_sdiff.mp convex o ho) mem

/-- The first assertion of Erdős 132 for the vertex set of any centrally symmetric
convex polygon, with an arbitrary center. The spectrum estimate is Altman's theorem. -/
theorem convex_polygon (A : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (convex : ConvexIndependent ℝ (Subtype.val : A → Plane)) (large : 5 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  classical
  let f := recenter o
  have absent := center_not_vertex A o symm convex (by omega)
  obtain ⟨m,num⟩ := Erdos132.CentralParity.even_card_without_origin
    (A.map f.toEquiv.toEmbedding) (recentered_closed A o symm) (recentered_absent A o absent)
  rw [card_map] at num
  let _ : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have bound := Erdos93.erdos_93 A A.card (by omega) rfl convex
  have sets : Erdos93.distinctDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
    unfold Erdos93.distinctDistances
    congr 1
    ext ⟨x,y⟩
    simp only [Finset.product_eq_sprod,mem_filter,mem_product,mem_offDiag,and_assoc]
  rw [sets] at bound
  exact two_rare_about A o symm m num (by omega) (by omega)

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.convex_polygon
