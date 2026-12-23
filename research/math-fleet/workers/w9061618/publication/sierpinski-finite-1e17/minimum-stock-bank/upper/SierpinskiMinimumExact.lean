import SierpinskiMinimumUpper
import SierpinskiMinimumLower

/-! Exact 649-family stock-cover minimum for the registered Sierpiński window. -/

namespace SierpinskiMinimum

/-- For the registered finite interval, the minimum number of families drawn from
the original 859-element Type I bank is exactly 649. Family choices are indexed by
their position in the original file. -/
theorem exact_stock_cover :
    ∃ S : List Nat, S.length=649 ∧ (∀ i ∈ S, i<859) ∧
      (∀ p, eligible p=true → ∃ i ∈ S, fits p (familyAt i)=true) ∧
      ∀ T : List Nat, (∀ i ∈ T, i<859) →
        (∀ p, eligible p=true → ∃ i ∈ T, fits p (familyAt i)=true) → S.length≤T.length := by
  refine ⟨SierpinskiFiniteRange17.selectedIndices,SierpinskiFiniteRange17.selected_count,
    SierpinskiFiniteRange17.selected_indices_valid,SierpinskiFiniteRange17.selected_cover,?_⟩
  intro T ti covers
  rw [SierpinskiFiniteRange17.selected_count]
  exact stock_cover_lower T ti covers

end SierpinskiMinimum
#print axioms SierpinskiMinimum.exact_stock_cover
