import ResidualEven2c4dLevels

/-! Exact witnesses for the distinguished-prime alternatives at exponent eight.
These are witnesses to the stripped equation, including avoidance of q itself. -/

namespace ResidualEven2c4d

theorem example_three : Balance 8 3 5 2 {11,43,257} := by
  constructor
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · decide
  · decide

theorem example_eleven : Balance 8 11 5 1 {3,43,257} := by
  constructor
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · decide
  · decide

theorem example_fortythree : Balance 8 43 3 1 {3,257} := by
  constructor
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · decide
  · decide

/-- At exponent eight, q = 3, 11 or 43 is necessary and sufficient for
an inner balance with q outside the support and not dividing the component. -/
theorem balance_eight_iff (q : ℕ) :
    (∃ b j S, q ∉ S ∧ ¬q ∣ 2^8+1 ∧ Balance 8 q b j S) ↔
        q = 3 ∨ q = 11 ∨ q = 43 := by
  constructor
  · rintro ⟨b, j, S, _, _, B⟩
    exact B.eight_forces (u := 1) rfl (by decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, 2, {11,43,257}, by decide, by decide, example_three⟩
    · exact ⟨5, 1, {3,43,257}, by decide, by decide, example_eleven⟩
    · exact ⟨3, 1, {3,257}, by decide, by decide, example_fortythree⟩

end ResidualEven2c4d
