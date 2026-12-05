import MathFleet.W114.SmallSubsets

/-! The bounded list retains every canonical finite subset. Reducing this
list does not require a decision procedure for equality of sets of labels. -/

open Finset

namespace MathFleet.W114.PositiveListSubsets

/-- Preserve the computed subsets as a list, avoiding equality tests on sets of subsets. -/
def subsetList (cap : ℕ) : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | x :: xs =>
    let rest := subsetList cap xs
    rest ++ rest.filterMap (fun U =>
      if (∏ f ∈ insert x U, f) ≤ cap then some (insert x U) else none)

theorem mem_subsetList {cap : ℕ} {xs : List ℕ} {U : Finset ℕ}
    (h : U ∈ smallSubsets cap xs) : U ∈ subsetList cap xs := by
  induction xs generalizing U with
  | nil => simpa [smallSubsets, subsetList] using h
  | cons x xs ih =>
    rcases Finset.mem_union.mp h with h | h
    · exact List.mem_append_left _ (ih h)
    · obtain ⟨hi, hc⟩ := Finset.mem_filter.mp h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, ih hs, by simp [hc]⟩)

theorem actual_pruned_subsets :
    (subsetList 129 [13,19,31,43,47]).length = 6 := by decide +kernel

end MathFleet.W114.PositiveListSubsets
