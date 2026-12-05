import H1Cell00SevenVertices
import H1Cell00FourthRegion

namespace W113Vega13.OriginalTwoSevenMasks
open scoped BigOperators

noncomputable def firstSeven (w : Vertex → ℝ) : ℝ :=
  w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
    w (.inr 3) + w (.inr 5) + w (.inr 6)

noncomputable def secondSeven (w : Vertex → ℝ) : ℝ :=
  w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
    w (.inr 3) + w (.inr 5) + w (.inr 7)

theorem sparse_of_one_light (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits 0) w)
    (h : firstSeven w ≤ 1 / 2 ∨ secondSeven w ≤ 1 / 2) : SparseHalf w := by
  rcases h with h₁ | h₂
  · exact OriginalSevenVertexHalf.sparse_of_seven_le w hw hc h₁
  · by_cases h₁ : firstSeven w ≤ 1 / 2
    · exact OriginalSevenVertexHalf.sparse_of_seven_le w hw hc h₁
    · exact OriginalFourthCone.sparse_of_fourth_region w hw hc (le_of_lt (lt_of_not_ge h₁)) h₂

theorem cell_zero_of_both_heavy
    (strong : ∀ (w : Vertex → ℝ), Admissible w →
      InStrongCell (OuterForms.bits 0) w → 1 / 2 < firstSeven w →
      1 / 2 < secondSeven w → SparseHalf w) : ChildRouter.SolvesCell 0 := by
  intro w hw hc
  by_cases h₁ : firstSeven w ≤ 1 / 2
  · exact sparse_of_one_light w hw hc (Or.inl h₁)
  · by_cases h₂ : secondSeven w ≤ 1 / 2
    · exact sparse_of_one_light w hw hc (Or.inr h₂)
    · exact strong w hw hc (lt_of_not_ge h₁) (lt_of_not_ge h₂)

end W113Vega13.OriginalTwoSevenMasks

#print axioms W113Vega13.OriginalTwoSevenMasks.sparse_of_one_light
#print axioms W113Vega13.OriginalTwoSevenMasks.cell_zero_of_both_heavy
