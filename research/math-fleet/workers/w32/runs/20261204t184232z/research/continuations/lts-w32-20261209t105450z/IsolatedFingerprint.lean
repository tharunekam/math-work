import Mathlib

namespace Fleet661

/-- Empty row stars have identical covered-edge fingerprints. -/
theorem isolated_row_fingerprint {α β : Type*} (G : α → β → Prop)
    (i i' : α) (j : β) (hi : ∀ c, ¬ G i c) (hi' : ∀ c, ¬ G i' c) :
    ∀ r c, (G r c ∧ (r = i ∨ c = j)) ↔
      (G r c ∧ (r = i' ∨ c = j)) := by
  intro r c
  constructor
  · rintro ⟨h, hr | hc⟩
    · subst r
      exact (hi c h).elim
    · exact ⟨h, Or.inr hc⟩
  · rintro ⟨h, hr | hc⟩
    · subst r
      exact (hi' c h).elim
    · exact ⟨h, Or.inr hc⟩

/-- Adding a column star to a row star does not change it exactly when all
edges of that column lie in that row. -/
theorem covered_row_star_iff {α β : Type*} (G : α → β → Prop)
    (i : α) (j : β) :
    (∀ r c, (G r c ∧ (r = i ∨ c = j)) ↔ (G r c ∧ r = i)) ↔
      (∀ r, G r j → r = i) := by
  constructor
  · intro h r hr
    exact ((h r j).mp ⟨hr, Or.inr rfl⟩).2
  · intro h r c
    constructor
    · rintro ⟨he, hr | hc⟩
      · exact ⟨he, hr⟩
      · subst c
        exact ⟨he, h r he⟩
    · rintro ⟨he, hr⟩
      exact ⟨he, Or.inl hr⟩

end Fleet661
