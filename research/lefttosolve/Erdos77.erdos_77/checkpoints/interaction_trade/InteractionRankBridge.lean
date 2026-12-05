import AbstractIsolation
import InteractionRank

namespace Erdos77InteractionRankBridge

open Erdos77AbstractIsolation Erdos77InteractionRank
open scoped BigOperators

variable {n r : ℕ}

abbrev Off (i : Fin n) := ↥(Finset.univ.erase i)

/-- A guard cost can be any real function of the four guard bits. The same
function is used before and after a row switch. -/
noncomputable def realRowCost (W : Matrix (Fin n) (Fin n) ℝ)
    (guard : Fin n → Bool → Bool → Bool → Bool → ℝ) (i : Fin n) (x : Row (Off i)) : ℝ :=
  guard i x.y x.z x.t x.s + ((if x.diagonal then W i i else 0) +
    ∑ j : Off i, if x.off j then W i j else 0)

/-- The feasible unsafe repair in row `i` changes no guard bit. -/
theorem dominance_of_repair_comparison (W : Matrix (Fin n) (Fin n) ℝ)
    (guard : Fin n → Bool → Bool → Bool → Bool → ℝ) (i : Fin n)
    (h : realRowCost W guard i (keep (Off i)) < realRowCost W guard i (repair (Off i))) :
    (∑ j ∈ Finset.univ.erase i, W i j) < W i i := by
  change guard i false false true true + (0 + ∑ j : Off i, W i j) <
    guard i false false true true + (W i i + ∑ _ : Off i, (0 : ℝ)) at h
  simp only [Finset.sum_const_zero, zero_add, add_zero, add_lt_add_iff_left] at h
  exact (Finset.sum_coe_sort (Finset.univ.erase i) (W i)) ▸ h

/-- Strict global isolation of the all-keep hitter implies row dominance in
every row: repairing just that row supplies a feasible unsafe competitor. -/
theorem dominance_of_global_isolation (W : Matrix (Fin n) (Fin n) ℝ)
    (guard : Fin n → Bool → Bool → Bool → Bool → ℝ)
    (hisolates : ∀ x : (i : Fin n) → Row (Off i), (∀ i, hits (x i)) →
      (∃ i, ¬ safe (x i)) →
      (∑ i, realRowCost W guard i (keep (Off i))) < ∑ i, realRowCost W guard i (x i)) :
    ∀ i, (∑ j ∈ Finset.univ.erase i, W i j) < W i i := by
  intro i
  let x (j : Fin n) : Row (Off j) := if j = i then repair (Off j) else keep (Off j)
  have hhit (j : Fin n) : hits (x j) := by
    by_cases h : j = i
    · simpa only [x, if_pos h] using (repair_hits_and_unsafe (Off j)).1
    · simpa only [x, if_neg h] using (keep_hits_and_safe (Off j)).1
  have hbad : ¬ safe (x i) := by
    simpa only [x, if_pos rfl] using (repair_hits_and_unsafe (Off i)).2
  have cheaper := hisolates x hhit ⟨i, hbad⟩
  have split (c : Fin n → ℝ) : (∑ j, c j) = (∑ j ∈ Finset.univ.erase i, c j) + c i :=
    (Finset.sum_erase_add Finset.univ c (Finset.mem_univ i)).symm
  have same : (∑ j ∈ Finset.univ.erase i, realRowCost W guard j (x j)) =
      ∑ j ∈ Finset.univ.erase i, realRowCost W guard j (keep (Off j)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [x, if_neg (Finset.ne_of_mem_erase hj)]
  rw [split (fun j => realRowCost W guard j (keep (Off j))),
      split (fun j => realRowCost W guard j (x j)), same] at cheaper
  apply dominance_of_repair_comparison W guard i
  simpa only [add_lt_add_iff_left, x, if_pos rfl] using cheaper

/-- Rank obstruction for the finite abstract product of row gadgets, allowing
arbitrary real factors and offsets and nonnegative original pair costs. -/
theorem size_le_of_global_isolation (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (f g : Fin r → Fin n → ℝ) (hform : HasInteractionForm W a b f g)
    (hnonneg : ∀ i j, 0 ≤ W i j) (guard : Fin n → Bool → Bool → Bool → Bool → ℝ)
    (hisolates : ∀ x : (i : Fin n) → Row (Off i), (∀ i, hits (x i)) →
      (∃ i, ¬ safe (x i)) →
      (∑ i, realRowCost W guard i (keep (Off i))) < ∑ i, realRowCost W guard i (x i)) :
    n ≤ r + 2 :=
  size_le_interactions_add_two W a b f g hform hnonneg
    (dominance_of_global_isolation W guard hisolates)

end Erdos77InteractionRankBridge

#print axioms Erdos77InteractionRankBridge.dominance_of_repair_comparison
#print axioms Erdos77InteractionRankBridge.dominance_of_global_isolation
#print axioms Erdos77InteractionRankBridge.size_le_of_global_isolation
