import Mathlib

open Finset
open scoped BigOperators

namespace Erdos132.CircleGrid

/-- Restrict the short-edge deficit to a fixed finite set of possible increments. -/
theorem deficit_budget {α : Type*} [DecidableEq α] (edges low : Finset α)
    (cost : α → ℕ) (K : ℕ)
    (cover : ∀ e ∈ edges, cost e < K → e ∈ low) :
    K * edges.card ≤ (∑ e ∈ edges, cost e) + ∑ e ∈ low, (K-cost e) := by
  let short := edges.filter (fun e => cost e < K)
  have contained : short ⊆ low := by
    intro e he
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp he
    exact cover e hm hc
  have restrict : (∑ e ∈ short, (K-cost e)) = ∑ e ∈ edges, (K-cost e) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hn
    have hc : K ≤ cost e := by
      by_contra! hh
      exact hn (Finset.mem_filter.mpr ⟨he, hh⟩)
    omega
  have mono : (∑ e ∈ short, (K-cost e)) ≤ ∑ e ∈ low, (K-cost e) :=
    Finset.sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => Nat.zero_le _)
  calc
    K * edges.card = ∑ _e ∈ edges, K := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ edges, (cost e + (K-cost e)) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    _ = (∑ e ∈ edges, cost e) + ∑ e ∈ edges, (K-cost e) := Finset.sum_add_distrib
    _ ≤ _ := by
      rw [restrict] at mono
      exact Nat.add_le_add_left mono _

def outerLow (forbidden : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range 6) ×ˢ (Finset.range 6)).filter
    (fun e => 0<e.1 ∧ 0<e.2 ∧ e.1+e.2 < 6 ∧ e ≠ forbidden)

private theorem lowWeights :
    (∑ e ∈ outerLow (1,1), (6-(e.1+e.2))) = 16 ∧
    (∑ e ∈ outerLow (2,2), (6-(e.1+e.2))) = 18 := by decide

/-- On a strictly convex monotone arc the increments have distinct slopes,
so in particular (1,1) and (2,2) cannot both occur. -/
theorem outer_arc (edges : Finset (ℕ × ℕ))
    (positive : ∀ e ∈ edges, 0<e.1 ∧ 0<e.2)
    (diagonal : (1,1) ∈ edges → (2,2) ∉ edges) :
    6*edges.card ≤ (∑ e ∈ edges, (e.1+e.2)) + 18 := by
  have get (z : ℕ × ℕ) (hz : z ∉ edges) :
      6*edges.card ≤ (∑ e ∈ edges, (e.1+e.2)) + ∑ e ∈ outerLow z, (6-(e.1+e.2)) := by
    apply deficit_budget edges (outerLow z) (fun e => e.1+e.2) 6
    intro e he hcost
    rcases positive e he with ⟨hx,hy⟩
    have hne : e ≠ z := fun h => hz (h ▸ he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hx,hy,hcost,hne⟩
  by_cases h : (1,1) ∈ edges
  · simpa only [lowWeights.2] using get (2,2) (diagonal h)
  · have lower := get (1,1) h
    rw [lowWeights.1] at lower
    omega

/-- For an interior observer |slope|<1. The only increment with horizontal
length less than three is (2,1). -/
theorem inner_arc (edges : Finset (ℕ × ℕ))
    (steep : ∀ e ∈ edges, 0<e.2 ∧ e.2 < e.1) :
    3*edges.card ≤ (∑ e ∈ edges, e.1) + 1 := by
  have h := deficit_budget edges ({(2,1)} : Finset (ℕ × ℕ)) Prod.fst 3 (by
    intro e he hc
    rcases steep e he with ⟨hy,hxy⟩
    apply Finset.mem_singleton.mpr
    apply Prod.ext <;> dsimp at * <;> omega)
  simpa using h

theorem two_outer_arcs (t E a b ua ub : ℕ)
    (hc : E ≤ a+b+2) (hvar : ua+ub ≤ 2*t)
    (ha : 6*a ≤ ua+18) (hb : 6*b ≤ ub+18) : 6*E ≤ 2*t+48 := by omega

theorem four_inner_arcs (t E a b c d ua ub uc ud : ℕ)
    (hc : E ≤ a+b+c+d+4) (hvar : ua+ub+uc+ud ≤ t)
    (ha : 3*a ≤ ua+1) (hb : 3*b ≤ ub+1) (hc' : 3*c ≤ uc+1) (hd : 3*d ≤ ud+1) :
    3*E ≤ t+16 := by omega

#print axioms deficit_budget
#print axioms outer_arc
#print axioms inner_arc
#print axioms two_outer_arcs
#print axioms four_inner_arcs

end Erdos132.CircleGrid
