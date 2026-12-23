import SierpinskiCompleteMinimumUpper
import SierpinskiCompleteMinimumLower

/-! Exact 653-family minimum cover theorem over the original 859 Type I families through 10^17. -/

namespace SierpinskiCompleteMinimum

/-- For every masked nonunit through 10^17, the minimum number of families drawn from
the original 859-element Type I bank is exactly 653. Family choices are indexed by
their position in the original file. -/
theorem exact_stock_cover :
    ∃ S : List Nat, S.length=653 ∧ (∀ i ∈ S, i<859) ∧
      (∀ p, eligible p=true → ∃ i ∈ S, fits p (familyAt i)=true) ∧
      ∀ T : List Nat, (∀ i ∈ T, i<859) →
        (∀ p, eligible p=true → ∃ i ∈ T, fits p (familyAt i)=true) → S.length≤T.length := by
  refine ⟨SierpinskiEntireFiniteRange17.selectedIndices,SierpinskiEntireFiniteRange17.selected_count,
    SierpinskiEntireFiniteRange17.selected_indices_valid,SierpinskiEntireFiniteRange17.selected_cover,?_⟩
  intro T ti covers
  rw [SierpinskiEntireFiniteRange17.selected_count]
  exact stock_cover_lower T ti covers

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.exact_stock_cover
