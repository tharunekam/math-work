import Std

namespace Erdos142Interval90.Remaining

/-- Possible ordered half sizes of a free set with at least 41 points. -/
def RemainingPairs (a b : Nat) : Prop :=
  (a = 21 ∧ b = 20) ∨ (a = 21 ∧ b = 21) ∨ (a = 23 ∧ b = 18) ∨
  (a = 24 ∧ b = 17) ∨ (a = 24 ∧ b = 18)

theorem ordered {a b : Nat} (order : b ≤ a) (capacity : a ≤ 24) (many : 41 ≤ a+b)
    (opposite : 22 ≤ a → b ≤ 18) : RemainingPairs a b := by
  by_cases small : a ≤ 21
  · have size : a = 21 := by omega
    by_cases low : b = 20
    · exact Or.inl ⟨size,low⟩
    · exact Or.inr (Or.inl ⟨size,by omega⟩)
  · have limit := opposite (by omega)
    by_cases middle : a ≤ 23
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · have size : a = 24 := by omega
      by_cases low : b = 17
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨size,low⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨size,by omega⟩)))

theorem balanced {a b : Nat} (many : 42 ≤ a+b) (limit : a = 24 → b ≤ 16)
    (cases : RemainingPairs a b) : a = 21 ∧ b = 21 := by
  rcases cases with h | h | h | h | h
  · omega
  · exact h
  · omega
  · have := limit h.1
    omega
  · have := limit h.1
    omega

end Erdos142Interval90.Remaining
