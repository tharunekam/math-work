import Mathlib

open scoped BigOperators
open Finset

namespace E138Regularity.OriginalMixedMark

/-- Count incidences using the same origin across all selected heights. -/
theorem fixed_origin_total_heights {X Z : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (H : Finset Z) (C : Z → Finset X) :
    ∃ x : X, (∑ z ∈ H, (C z).card) ≤ Fintype.card X * (H.filter (fun z => x ∈ C z)).card := by
  classical
  let n (x : X) := (H.filter fun z => x ∈ C z).card
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image univ n Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hrow (z : Z) : (C z).card = ∑ a : X, (if a ∈ C z then 1 else 0 : ℕ) := by
    simp
  have hcol (a : X) : (∑ z ∈ H, (if a ∈ C z then 1 else 0 : ℕ)) = n a := by
    simp [n]
  calc
    (∑ z ∈ H, (C z).card) = ∑ z ∈ H, ∑ a : X, (if a ∈ C z then 1 else 0 : ℕ) := by simp_rw [hrow]
    _ = ∑ a : X, ∑ z ∈ H, (if a ∈ C z then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ a : X, n a := by simp_rw [hcol]
    _ ≤ ∑ _a : X, n x := Finset.sum_le_sum hmax
    _ = _ := by simp [n]

/-- Count incidences using the same origin across all selected heights. -/
theorem fixed_origin_many_heights {X Z : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (H : Finset Z) (C : Z → Finset X) (r : ℕ)
    (hr : ∀ z ∈ H, r ≤ (C z).card) :
    ∃ x : X, H.card * r ≤ Fintype.card X * (H.filter (fun z => x ∈ C z)).card := by
  obtain ⟨x,hx⟩ := fixed_origin_total_heights H C
  refine ⟨x,?_⟩
  calc
    H.card * r = ∑ _z ∈ H, r := by simp
    _ ≤ ∑ z ∈ H, (C z).card := Finset.sum_le_sum hr
    _ ≤ _ := hx

end E138Regularity.OriginalMixedMark
