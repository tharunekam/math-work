import Mathlib

namespace OMA.OriginalChartCover
open Finset
open scoped BigOperators

/-- Combine the lists from different coordinate orientations. All the
individual exceptions are measured on the same marked original domain.
The new family has exactly the product of their sizes; no input density
is recomputed after choosing an individual model. -/
theorem joint_original_orientations {I X : Type*} [Fintype I] [DecidableEq I]
    (S : Finset X) (count : I → ℕ) (exception : I → Finset X)
    (belongs : ∀ i, exception i ⊆ S)
    (fits : (i : I) → X → Fin (count i) → Prop)
    (every : ∀ i x, x ∈ S → x ∉ exception i → ∃ a, fits i x a) :
    ∃ R : Finset X, R ⊆ S ∧ R.card ≤ ∑ i, (exception i).card ∧
      Fintype.card ((i : I) → Fin (count i)) = ∏ i, count i ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ a : (i : I) → Fin (count i), ∀ i, fits i x (a i) := by
  classical
  let R := univ.biUnion exception
  have sub : R ⊆ S := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact belongs i hi
  refine ⟨R, sub, card_biUnion_le, ?_, ?_⟩
  · simp [Fintype.card_pi]
  · intro x hx
    by_cases missing : x ∈ R
    · exact Or.inl missing
    · right
      have each (i : I) : ∃ a, fits i x a := by
        apply every i x hx
        intro hi
        exact missing (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
      choose a ha using each
      exact ⟨a, ha⟩

end OMA.OriginalChartCover
