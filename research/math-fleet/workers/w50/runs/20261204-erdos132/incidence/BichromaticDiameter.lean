module
public import BichromaticFiber
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public section

namespace Erdos132.BichromaticDiameter

open Finset Erdos132.DiameterArc
open scoped Classical

/-- The number of unordered red-blue diameter pairs is at most the number
of sites. Here both orientations are counted on the left. -/
theorem bichromatic_edges (A : Finset Plane) (color : Plane → Bool) (D : ℝ) (pos : 0 < D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, color x ≠ color y → dist x y ≤ D) :
    (A.offDiag.filter fun p => color p.1 ≠ color p.2 ∧ dist p.1 p.2 = D).card ≤ 2*A.card := by
  classical
  let Adj (x y : Plane) := color x ≠ color y ∧ dist x y = D
  have sym {x y : Plane} (h : Adj x y) : Adj y x :=
    ⟨Ne.symm h.1,(dist_comm _ _).trans h.2⟩
  let F := fun x : Plane => A.filter (Adj x)
  let H := A.filter fun x => 2 ≤ (F x).card
  let L := A \ H
  let G := fun x : Plane => H.filter (Adj x)
  have aux (x : Plane) (_ : x ∈ H) : (G x).card ≤ 2 := by
    let red := A.filter (fun y => color y=color x)
    let blue := A.filter (fun y => color y≠color x)
    have ub (y : Plane) (hy : y ∈ blue) (z : Plane) (hz : z ∈ red) : dist y z ≤ D :=
      upper y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 (by
        rw [(mem_filter.mp hz).2]
        exact (mem_filter.mp hy).2)
    apply le_trans _ (BichromaticFiber.shared_neighbors_le_two red blue x D pos ub)
    apply card_le_card
    intro y hy
    obtain ⟨yh,hxy⟩ := mem_filter.mp hy
    obtain ⟨yA,ybig⟩ := mem_filter.mp yh
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (F y).card)
    have other : ∃ z ∈ F y, z≠x := by
      by_cases eq : a=x
      · exact ⟨b,hb,fun e => hab (eq.trans e.symm)⟩
      · exact ⟨a,ha,eq⟩
    obtain ⟨z,hz,zx⟩ := other
    obtain ⟨zA,hyz⟩ := mem_filter.mp hz
    have col : color z=color x := by
      have a : color x ≠ color y := hxy.1
      have b : color y ≠ color z := hyz.1
      cases hx : color x <;> cases hy : color y <;> cases hz : color z <;> simp_all
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨yA,Ne.symm hxy.1⟩,(sym hxy).2,
      z,mem_filter.mpr ⟨zA,col⟩,zx,hyz.2⟩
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
  have cover : A.offDiag.filter (fun p => color p.1 ≠ color p.2 ∧ dist p.1 p.2 = D) ⊆ (E ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    by_cases xh : x ∈ H
    · by_cases yh : y ∈ H
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨x,xh,mem_image.mpr ⟨y,mem_filter.mpr ⟨yh,hd⟩,rfl⟩⟩))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,yh⟩,mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hx,sym hd⟩,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨hx,xh⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,rfl⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have first := card_union_le E M
  have imgs : (M.image Prod.swap).card ≤ M.card := card_image_le
  have part : L.card + H.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Erdos132.BichromaticDiameter

#print axioms Erdos132.BichromaticDiameter.bichromatic_edges
