import Mathlib

namespace Fleet661

theorem fixedContextRank_first_diagonal (m e : ℕ)
    (hm : 0 < m) (he : e < 2 * m) :
    ∃ k l : ℕ, k < m ∧ l ≤ m ∧ e + k = m - 1 + l := by
  by_cases h : e ≤ m - 1
  · refine ⟨m - 1 - e, 0, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨0, e - (m - 1), ?_, ?_, ?_⟩ <;> omega

theorem fixedContextRank_second_diagonal (m e : ℕ)
    (hm : 0 < m) (he : e < 2 * m) :
    ∃ k l : ℕ, k ≤ m ∧ l < m ∧ e + k = m + l := by
  by_cases h : e ≤ m
  · refine ⟨m - e, 0, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨0, e - m, ?_, ?_, ?_⟩ <;> omega

end Fleet661
