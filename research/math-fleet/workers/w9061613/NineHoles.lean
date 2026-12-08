import Std

universe u

namespace PentominoNineHoles

/-- The corners are numbered clockwise. Edge zero joins corners zero
and one. The four edge budgets count only cells outside the corners. -/
theorem clean_double_corner
    (c₀ c₁ c₂ c₃ e₀ e₁ e₂ e₃ : Nat)
    (h₀ : 2 ≤ c₀) (h₁ : 2 ≤ c₁) (h₂ : 2 ≤ c₂) (h₃ : 2 ≤ c₃)
    (budget : c₀ + c₁ + c₂ + c₃ + e₀ + e₁ + e₂ + e₃ ≤ 9) :
    (c₀ = 2 ∧ c₁ = 2 ∧ c₃ = 2 ∧ e₃ = 0 ∧ e₀ = 0) ∨
    (c₁ = 2 ∧ c₂ = 2 ∧ c₀ = 2 ∧ e₀ = 0 ∧ e₁ = 0) ∨
    (c₂ = 2 ∧ c₃ = 2 ∧ c₁ = 2 ∧ e₁ = 0 ∧ e₂ = 0) ∨
    (c₃ = 2 ∧ c₀ = 2 ∧ c₂ = 2 ∧ e₂ = 0 ∧ e₃ = 0) := by
  omega

/-- Equality here concerns the full state of the four edge frontiers. -/
theorem propagate_frontier {α : Type u} (state : Nat → α) (extend : α → α)
    (step : ∀ n ≥ 55, state (n+1) = extend (state n))
    (repeatState : state 55 = state 61) (k : Nat) :
    state (55+k) = state (61+k) := by
  induction k with
  | zero => exact repeatState
  | succ k ih =>
    change state ((55+k)+1) = state ((61+k)+1)
    rw [step (55+k) (by omega), step (61+k) (by omega), ih]

/-- Thirty-one directly checked widths and one equality of frontier
states imply the series of edge tests at every side at least thirty. -/
theorem all_widths {α : Type u} (state : Nat → α) (extend : α → α) (P : α → Prop)
    (step : ∀ n ≥ 55, state (n+1) = extend (state n))
    (repeatState : state 55 = state 61)
    (finite : ∀ n, 30 ≤ n → n ≤ 60 → P (state n)) :
    ∀ n, 30 ≤ n → P (state n) := by
  intro n
  refine Nat.strongRecOn (motive := fun k => 30 ≤ k → P (state k)) n ?_
  intro n ih hn
  by_cases ending : n ≤ 60
  · exact finite n hn ending
  · have cycle := propagate_frontier state extend step repeatState (n-61)
    have left : 55+(n-61) = n-6 := by omega
    have right : 61+(n-61) = n := by omega
    rw [left, right] at cycle
    rw [← cycle]
    exact ih (n-6) (by omega) (by omega)

end PentominoNineHoles

#print axioms PentominoNineHoles.clean_double_corner
#print axioms PentominoNineHoles.all_widths
