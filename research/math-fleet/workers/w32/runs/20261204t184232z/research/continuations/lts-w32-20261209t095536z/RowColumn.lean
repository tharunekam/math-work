import Mathlib

namespace Fleet661

/-- The singleton nonfull fingerprint decodes both row and column. -/
theorem row_column_singleton_decode {α β : Type*}
    (i i' : α) (j j' : β)
    (h : ∀ r c, (r = i ∧ c = j) ↔ (r = i' ∧ c = j')) :
    i = i' ∧ j = j' := by
  exact (h i j).mp ⟨rfl, rfl⟩

/-- The complementary fingerprint also decodes both row and column, even at t=2. -/
theorem row_column_complement_decode {α β : Type*}
    [Nontrivial α] [Nontrivial β]
    (i i' : α) (j j' : β)
    (h : ∀ r c, (r ≠ i ∧ c ≠ j) ↔ (r ≠ i' ∧ c ≠ j')) :
    i = i' ∧ j = j' := by
  constructor
  · by_contra hi
    obtain ⟨c, hc⟩ := exists_ne j'
    exact ((h i c).mpr ⟨hi, hc⟩).1 rfl
  · by_contra hj
    obtain ⟨r, hr⟩ := exists_ne i'
    exact ((h r j).mpr ⟨hr, hj⟩).2 rfl

/-- Covering every opposite line requires at least two selected own-line slots. -/
theorem row_column_two_selected {α : Type*} [Nonempty α]
    (s : Finset α) (h : ∀ j, ∃ c ∈ s, c ≠ j) :
    2 ≤ s.card := by
  classical
  obtain ⟨a, ha, _⟩ := h (Classical.choice inferInstance)
  obtain ⟨b, hb, hba⟩ := h a
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  simpa [Ne.symm hba] using Finset.card_le_card hsub

end Fleet661
