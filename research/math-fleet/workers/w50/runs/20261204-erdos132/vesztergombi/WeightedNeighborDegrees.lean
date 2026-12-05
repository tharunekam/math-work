import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace Erdos132.WeightedNeighbors
open Finset
open scoped Classical

/-- Refined arc count when a vertex has at most four neighbors of degree at
least two. The third and fourth such neighbors each cost one directed arc. -/
theorem card_arcs_refined {α : Type*} (T : Finset α) (N : α → Finset α) (arcs : Finset (α×α))
    (support : ∀ e ∈ arcs, e.1 ∈ T ∧ e.2 ∈ T ∧ e.2 ∈ N e.1)
    (symmetric : ∀ x ∈ T, ∀ y ∈ T, y ∈ N x → x ∈ N y)
    (cap : ∀ x ∈ T, ((N x).filter (fun y => 2 ≤ (N y).card)).card ≤ 4) :
    arcs.card ≤ 2*T.card +
      (T.filter (fun x => 3 ≤ ((N x).filter (fun y => 2 ≤ (N y).card)).card)).card +
      (T.filter (fun x => 4 ≤ ((N x).filter (fun y => 2 ≤ (N y).card)).card)).card := by
  classical
  let H := T.filter (fun x => 2 ≤ (N x).card)
  let L := T \ H
  let F (x : α) := (N x).filter (fun y => 2 ≤ (N y).card)
  let E := H.biUnion fun x => (F x).image (fun y => (x,y))
  let M := L.biUnion fun x => (N x).image (fun y => (x,y))
  have heavy (k : ℕ) : (H.filter (fun x => k ≤ (F x).card)).card ≤
      (T.filter (fun x => k ≤ (F x).card)).card := by
    apply card_le_card
    intro x hx
    obtain ⟨xh,bound⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp xh).1,bound⟩
  have ecap : E.card ≤ 2*H.card +
      (H.filter (fun x => 3 ≤ (F x).card)).card +
      (H.filter (fun x => 4 ≤ (F x).card)).card := by
    calc
      _ ≤ ∑ x ∈ H, ((F x).image (fun y => (x,y))).card := card_biUnion_le
      _ ≤ ∑ x ∈ H, ((2 + (if 3 ≤ (F x).card then 1 else 0)) +
                         (if 4 ≤ (F x).card then 1 else 0)) := by
        apply sum_le_sum
        intro x xh
        apply card_image_le.trans
        have small : (F x).card ≤ 4 := cap x (mem_filter.mp xh).1
        split <;> split <;> omega
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←card_filter,←card_filter]
        simp [Nat.mul_comm]
  have mcap : M.card ≤ L.card := by
    have bound := card_biUnion_le_card_mul L (fun x => (N x).image (fun y => (x,y))) 1 (by
      intro x hx
      apply card_image_le.trans
      obtain ⟨xt,notHigh⟩ := mem_sdiff.mp hx
      have notLarge : ¬ 2 ≤ (N x).card := fun h => notHigh (mem_filter.mpr ⟨xt,h⟩)
      omega)
    simpa only [Nat.mul_one] using bound
  have cover : arcs ⊆ (E ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨xt,yt,adj⟩ := support _ hxy
    by_cases xh : x ∈ H
    · by_cases yh : y ∈ H
      · have fy : y ∈ F x := mem_filter.mpr ⟨adj,(mem_filter.mp yh).2⟩
        exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨x,xh,mem_image.mpr ⟨y,fy,rfl⟩⟩))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨yt,yh⟩,
          mem_image.mpr ⟨x,symmetric x xt y yt adj,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨xt,xh⟩,mem_image.mpr ⟨y,adj,rfl⟩⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  have inner := card_union_le E M
  have images : (M.image Prod.swap).card ≤ M.card := card_image_le
  have splitT : L.card+H.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have three := heavy 3
  have four := heavy 4
  change arcs.card ≤ 2*T.card + (T.filter (fun x => 3 ≤ (F x).card)).card +
    (T.filter (fun x => 4 ≤ (F x).card)).card
  omega

end Erdos132.WeightedNeighbors
#print axioms Erdos132.WeightedNeighbors.card_arcs_refined
