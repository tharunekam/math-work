import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos132.WeightedNeighbors
open Finset
open scoped Classical

private theorem fiber_bound {α : Type*} (B : Finset α) (F : α → Finset α) (k : ℕ)
    (cap : ∀ x∈B, (F x).card≤k) :
    (B.biUnion fun x => (F x).image (fun y => (x,y))).card≤k*B.card := by
  classical
  calc
    _ ≤ ∑ x ∈ B, ((F x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, k := sum_le_sum (fun x hx => card_image_le.trans (cap x hx))
    _ = _ := by simp [Nat.mul_comm]

/-- A symmetric finite graph supported on T, with two high-degree neighbors
at ordinary vertices and four at marked vertices, has at most |T| plus
the number of marked vertices of degree at least two unoriented edges.
The conclusion counts directed arcs explicitly. -/
theorem card_arcs {α : Type*} (T O : Finset α) (N : α → Finset α) (arcs : Finset (α×α))
    (support : ∀ e∈arcs, e.1∈T ∧ e.2∈T ∧ e.2∈N e.1)
    (symmetric : ∀ x∈T, ∀ y∈T, y∈N x → x∈N y)
    (ordinary : ∀ x∈T, x∉O → ((N x).filter (fun y => 2≤(N y).card)).card≤2)
    (marked : ∀ x∈T, x∈O → ((N x).filter (fun y => 2≤(N y).card)).card≤4) :
    arcs.card≤2*(T.card+((T.filter (fun x => 2≤(N x).card)) ∩ O).card) := by
  classical
  let H := T.filter (fun x => 2≤(N x).card)
  let U := H ∩ O
  let C := H \ U
  let L := T \ H
  let F (x : α) := (N x).filter (fun y => 2≤(N y).card)
  let E₂ := C.biUnion fun x => (F x).image (fun y => (x,y))
  let E₄ := U.biUnion fun x => (F x).image (fun y => (x,y))
  let M := L.biUnion fun x => (N x).image (fun y => (x,y))
  have ccap : E₂.card≤2*C.card := by
    apply fiber_bound
    intro x hx
    obtain ⟨high,out⟩ := mem_sdiff.mp hx
    have xt : x∈T := (mem_filter.mp high).1
    exact ordinary x xt (fun om => out (mem_inter.mpr ⟨high,om⟩))
  have ucap : E₄.card≤4*U.card := by
    apply fiber_bound
    intro x hx
    obtain ⟨high,om⟩ := mem_inter.mp hx
    exact marked x (mem_filter.mp high).1 om
  have mcap : M.card≤L.card := by
    apply le_trans (fiber_bound L N 1 ?_) (by simp)
    intro x hx
    obtain ⟨xt,notHigh⟩ := mem_sdiff.mp hx
    have notLarge : ¬2≤(N x).card := fun h => notHigh (mem_filter.mpr ⟨xt,h⟩)
    omega
  have cover : arcs ⊆ ((E₂ ∪ E₄) ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨xt,yt,adj⟩ := support _ hxy
    by_cases xh : x∈H
    · by_cases yh : y∈H
      · have fy : y∈F x := mem_filter.mpr ⟨adj,(mem_filter.mp yh).2⟩
        by_cases oh : x∈O
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨x,mem_inter.mpr ⟨xh,oh⟩,mem_image.mpr ⟨y,fy,rfl⟩⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
            ⟨x,mem_sdiff.mpr ⟨xh,fun hu => oh (mem_inter.mp hu).2⟩,mem_image.mpr ⟨y,fy,rfl⟩⟩)))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨yt,yh⟩,
          mem_image.mpr ⟨x,symmetric x xt y yt adj,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨xt,xh⟩,mem_image.mpr ⟨y,adj,rfl⟩⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  have first := card_union_le E₂ E₄
  have middleUnion := card_union_le (E₂∪E₄) M
  have imgs : (M.image Prod.swap).card≤M.card := card_image_le
  have hsplit : C.card+U.card=H.card := card_sdiff_add_card_eq_card (show U ⊆ H from fun _ hu => (mem_inter.mp hu).1)
  have tsplit : L.card+H.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change arcs.card≤2*(T.card+U.card)
  omega

end Erdos132.WeightedNeighbors
#print axioms Erdos132.WeightedNeighbors.card_arcs
