import BichromaticFiber
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.TriangleFreeDiameter

open Finset Erdos132.PlanarGram
open scoped Classical

/-- If each site has at most two neighbors of degree at least two, the
symmetric graph on a finite set has at most n unoriented edges. -/
theorem core_bound {α : Type*} (A : Finset α) (Adj : α → α → Prop)
    (symmetric : ∀ {x y}, Adj x y → Adj y x)
    (thin : ∀ x ∈ A, (A.filter (fun y => Adj x y ∧ 2 ≤ (A.filter (Adj y)).card)).card ≤ 2) :
    (A.offDiag.filter (fun e => Adj e.1 e.2)).card ≤ 2*A.card := by
  classical
  let F := fun x : α => A.filter (Adj x)
  let H := A.filter fun x => 2 ≤ (F x).card
  let L := A \ H
  let G := fun x : α => H.filter (Adj x)
  have aux (x : α) (hx : x ∈ H) : (G x).card ≤ 2 := by
    apply le_trans _ (thin x (mem_filter.mp hx).1)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    obtain ⟨ya,degree⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ya,hxy,degree⟩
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
  have cover : A.offDiag.filter (fun p => Adj p.1 p.2) ⊆ (E ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    by_cases xh : x ∈ H
    · by_cases yh : y ∈ H
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨x,xh,mem_image.mpr ⟨y,mem_filter.mpr ⟨yh,hd⟩,rfl⟩⟩))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,yh⟩,mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hx,symmetric hd⟩,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨hx,xh⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,rfl⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have first := card_union_le E M
  have imgs : (M.image Prod.swap).card ≤ M.card := card_image_le
  have part : L.card + H.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega


private def isEdge {κ : Type*} (color : Plane → κ) (D : ℝ) (x y : Plane) : Prop :=
  color x ≠ color y ∧ dist x y = D

/-- The farthest pairs of different colors satisfy the canonical n-edge
bound whenever the graph of the extremal color pairs is triangle-free.
An arbitrary triangle-free graph containing those color pairs suffices. -/
theorem triangle_free_edges {κ : Type*} (A : Finset Plane) (color : Plane → κ)
    (H : κ → κ → Prop)
    (noTriangle : ∀ {a b c}, H a b → H b c → H a c → False)
    (D : ℝ) (pos : 0 < D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, color x ≠ color y → dist x y ≤ D)
    (fits : ∀ x ∈ A, ∀ y ∈ A, color x ≠ color y → dist x y = D → H (color x) (color y)) :
    (A.offDiag.filter (fun e => color e.1 ≠ color e.2 ∧ dist e.1 e.2 = D)).card ≤ 2*A.card := by
  classical
  refine (card_le_card ?_).trans (core_bound A (isEdge color D) ?_ ?_)
  · intro e he
    obtain ⟨off,h⟩ := mem_filter.mp he
    apply mem_filter.mpr
    exact ⟨off,h⟩
  · intro x y h
    exact ⟨Ne.symm h.1,(dist_comm _ _).trans h.2⟩
  intro x hx
  let R := A.filter (fun z => ¬H (color x) (color z))
  let B := A.filter (fun y => H (color x) (color y))
  have ub (y) (hy : y ∈ B) (z) (hz : z ∈ R) : dist y z ≤ D := by
    obtain ⟨hy,adj⟩ := mem_filter.mp hy
    obtain ⟨hz,nonadj⟩ := mem_filter.mp hz
    exact upper _ hy _ hz (fun h => nonadj (h ▸ adj))
  apply le_trans _ (Erdos132.BichromaticFiber.shared_neighbors_le_two R B x D pos ub)
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy
  obtain ⟨hy,hxy,degree⟩ := hy
  have xy := fits _ hx _ hy hxy.1 hxy.2
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp degree
  have other : ∃ z ∈ A.filter (isEdge color D y), z ≠ x := by
    by_cases eq : a=x
    · exact ⟨b,hb,fun h => ab (eq.trans h.symm)⟩
    · exact ⟨a,ha,eq⟩
  obtain ⟨z,hz,zx⟩ := other
  obtain ⟨hz,hyz⟩ := mem_filter.mp hz
  have yz := fits _ hy _ hz hyz.1 hyz.2
  have far : ¬H (color x) (color z) := noTriangle xy yz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,xy⟩,(dist_comm _ _).trans hxy.2,
    z,mem_filter.mpr ⟨hz,far⟩,zx,hyz.2⟩

end Erdos132.TriangleFreeDiameter

#print axioms Erdos132.TriangleFreeDiameter.core_bound
#print axioms Erdos132.TriangleFreeDiameter.triangle_free_edges
