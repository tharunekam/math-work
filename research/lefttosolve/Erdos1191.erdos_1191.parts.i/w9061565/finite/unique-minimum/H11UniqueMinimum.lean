import H11InsertionUnique
import H11InsertionUpper

namespace H11UniqueMinimum

open H11Complete (Original)

/-- Among the missing nonnegative marks below 298, 202 is the unique mark
which can be inserted after deleting exactly fifty marks of the original ruler. -/
theorem optimal_insertion_iff (x : ℕ) (small : x < 298) (fresh : x ∉ Original) :
    (∃ D : Finset ℕ, (D : Set ℕ) ⊆ Original ∧ D.card = 50 ∧
        IsSidon (insert x (Original \ (D : Set ℕ)))) ↔ x = 202 := by
  constructor
  · rintro ⟨D, _, size, restored⟩
    by_contra h
    have := H11InsertionUnique.alternate_insertions x small fresh h D restored
    omega
  · rintro rfl
    exact ⟨H11InsertionUpper.deleted, H11InsertionUpper.deleted_subset,
      H11InsertionUpper.deleted_card, H11InsertionUpper.restored⟩

end H11UniqueMinimum
