module
public import RefinedFiber
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/-- The ordered diameter pairs of a planar set number at most twice its cardinality. -/
theorem diameter_edges_of_charts (A : Finset Plane) (D : ℝ)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (charts : ∀ x ∈ A, ∀ z ∈ A, dist x z = D → ∃ f : Plane → Plane,
      Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card ≤ 2*A.card := by
  classical
  let F := fun x : Plane => A.filter (fun y => dist x y = D)
  let H := A.filter fun x => 2 ≤ (F x).card
  let L := A \ H
  let G := fun x : Plane => H.filter fun y => dist x y = D
  have aux (x : Plane) (hx : x ∈ H) : (G x).card ≤ 2 := by
    have hxA := (mem_filter.mp hx).1
    have h2 : 2 ≤ (F x).card := (mem_filter.mp hx).2
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (F x).card)
    obtain ⟨hzA,hxz⟩ := mem_filter.mp hz
    have chart := charts x hxA z hzA hxz
    apply le_trans _ (diameter_fiber_other_of_chart A x D D upper chart)
    apply card_le_card
    intro y hxy
    obtain ⟨hy,distxy⟩ := mem_filter.mp hxy
    have hyA := (mem_filter.mp hy).1
    have hy2 : 2 ≤ (F y).card := (mem_filter.mp hy).2
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1 < (F y).card)
    refine mem_filter.mpr ⟨hyA,distxy,?_⟩
    by_cases eq : u = x
    · exact ⟨v,(mem_filter.mp hv).1,fun h => huv (eq.trans h.symm),(mem_filter.mp hv).2⟩
    · exact ⟨u,(mem_filter.mp hu).1,eq,(mem_filter.mp hu).2⟩
  let E := H.biUnion fun x => (G x).image (fun y => (x,y))
  let M := L.biUnion fun x => (F x).image (fun y => (x,y))
  have e : E.card ≤ 2*H.card := calc
    E.card ≤ ∑ x ∈ H, ((G x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _ ∈ H, 2 := sum_le_sum (fun x hx => card_image_le.trans (aux x hx))
    _ = 2*H.card := by simp [Nat.mul_comm]
  have m : M.card ≤ L.card := calc
    M.card ≤ ∑ x ∈ L, ((F x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, 1 := by
      apply sum_le_sum
      intro x hx
      have no := (mem_sdiff.mp hx).2
      have xA := (mem_sdiff.mp hx).1
      have bound : ¬ 2 ≤ (F x).card := fun h => no (mem_filter.mpr ⟨xA,h⟩)
      exact card_image_le.trans (by omega)
    _ = L.card := by simp
  have cover : A.offDiag.filter (fun p => dist p.1 p.2 = D) ⊆ (E ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    by_cases xh : x ∈ H
    · by_cases yh : y ∈ H
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨x,xh,mem_image.mpr ⟨y,mem_filter.mpr ⟨yh,hd⟩,rfl⟩⟩))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,yh⟩,mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hx,(dist_comm y x).trans hd⟩,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨hx,xh⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,rfl⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have first := card_union_le E M
  have imgs : (M.image Prod.swap).card ≤ M.card := card_image_le
  have part : L.card + H.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

#print axioms diameter_edges_of_charts
end Erdos132.DiameterArc
