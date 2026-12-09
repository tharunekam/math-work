import Mathlib

namespace Fleet661

/-- Two opposite slots in one row suffice to decode that row from the nondivision fingerprint. -/
theorem partial_fingerprint_row_decode {α β : Type*}
    (G : α → β → Prop) (i i' : α) (j j' a b : β)
    (hab : a ≠ b) (ha : G i a) (hb : G i b)
    (h : ∀ r c, (G r c ∧ r ≠ i ∧ c ≠ j) ↔
      (G r c ∧ r ≠ i' ∧ c ≠ j')) : i = i' := by
  classical
  by_contra hi
  by_cases hja : a = j'
  · have hbj : b ≠ j' := by
      intro hb'
      exact hab (hja.trans hb'.symm)
    exact ((h i b).mpr ⟨hb, hi, hbj⟩).2.1 rfl
  · exact ((h i a).mpr ⟨ha, hi, hja⟩).2.1 rfl

/-- Dual degree-two column decoding. -/
theorem partial_fingerprint_col_decode {α β : Type*}
    (G : α → β → Prop) (i i' a b : α) (j j' : β)
    (hab : a ≠ b) (ha : G a j) (hb : G b j)
    (h : ∀ r c, (G r c ∧ r ≠ i ∧ c ≠ j) ↔
      (G r c ∧ r ≠ i' ∧ c ≠ j')) : j = j' := by
  classical
  by_contra hj
  by_cases hia : a = i'
  · have hbi : b ≠ i' := by
      intro hb'
      exact hab (hia.trans hb'.symm)
    exact ((h b j).mpr ⟨hb, hbi, hj⟩).2.2 rfl
  · exact ((h a j).mpr ⟨ha, hia, hj⟩).2.2 rfl

/-- If distinct rows collide, every opposite edge of the first row is in the second column. -/
theorem partial_fingerprint_row_collision {α β : Type*}
    (G : α → β → Prop) (i i' : α) (j j' : β)
    (hi : i ≠ i')
    (h : ∀ r c, (G r c ∧ r ≠ i ∧ c ≠ j) ↔
      (G r c ∧ r ≠ i' ∧ c ≠ j')) :
    ∀ c, G i c → c = j' := by
  classical
  intro c hc
  by_contra hne
  exact ((h i c).mpr ⟨hc, hi, hne⟩).2.1 rfl

end Fleet661
