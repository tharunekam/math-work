import Mathlib

namespace Erdos132.PrimePowerChart

open Finset

/-- Inverse norms are powers of one prime if every nontrivial class has a
same-sign wedge step multiplying the base's norm by a power of that prime. -/
theorem power_descent {ι : Type*} (p : ℕ) (weight : ι → ℕ)
    (step : ∀ i, weight i = 1 ∨
      ∃ j e, weight j < weight i ∧ weight i = p^e * weight j) :
    ∀ i, ∃ e, weight i = p^e := by
  have inductionStep (n : ℕ) : ∀ i, weight i = n → ∃ e, weight i = p^e := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      rcases step i with hOne | ⟨j,e,hj,he⟩
      · exact ⟨0,by simpa using hOne⟩
      · obtain ⟨t,ht⟩ := ih (weight j) (lt_of_lt_of_eq hj hi) j rfl
        exact ⟨e+t,by rw [he,ht,pow_add]⟩
  exact fun i => inductionStep (weight i) i rfl

/-- Solving the cubic-root ray condition at the two possible anchor heights. -/
theorem real_projection (x h : ℝ) (height : h^2 = 1/12 ∨ h^2 = 3/4)
    (ray : 3*(x-1/2)^2 = h^2) :
    x = 1/3 ∨ x = 2/3 ∨ x = 0 ∨ x = 1 := by
  rcases height with small | large
  · have prod : (3*x-1)*(3*x-2) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with h₁ | h₂
    · left; linarith
    · right; left; linarith
  · have prod : x*(x-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with h₁ | h₂
    · exact Or.inr (Or.inr (Or.inl h₁))
    · right; right; right; linarith

/-- A diameter bounds the four possible off-axis sites of the cubic chart.
The coordinates used here are (2 Re z-1, 2 sqrt(3) Im z). -/
theorem cubic_card (A : Finset (ℤ × ℤ))
    (chart : ∀ v ∈ A, v = (-1,0) ∨ v = (1,0) ∨ v = (0,-3) ∨
      v = (0,-1) ∨ v = (0,1) ∨ v = (0,3))
    (diam : ∀ u ∈ A, ∀ v ∈ A, 3*(u.1-v.1)^2 + (u.2-v.2)^2 ≤ 12) :
    A.card ≤ 4 := by
  classical
  by_cases low : (0,-3) ∈ A
  · have h : A ⊆ {(-1,0),(1,0),(0,-3),(0,-1)} := by
      intro v hv
      rcases chart v hv with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | (have bad := diam _ low _ hv; norm_num at bad)
    exact (Finset.card_le_card h).trans (by decide)
  by_cases high : (0,3) ∈ A
  · have h : A ⊆ {(-1,0),(1,0),(0,1),(0,3)} := by
      intro v hv
      rcases chart v hv with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | contradiction | (have bad := diam _ high _ hv; norm_num at bad)
    exact (Finset.card_le_card h).trans (by decide)
  · have h : A ⊆ {(-1,0),(1,0),(0,-1),(0,1)} := by
      intro v hv
      rcases chart v hv with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | contradiction
    exact (Finset.card_le_card h).trans (by decide)

/-- The mixed rational-angle chart permits at most six off-circle sites
in the high-order regime. This is the exact numerical majority transfer. -/
theorem six_outliers (n c : ℕ) (lower : 17 ≤ n) (outliers : n ≤ c+6) :
    2*n/3 ≤ c := by omega

#print axioms power_descent
#print axioms real_projection
#print axioms cubic_card
#print axioms six_outliers

end Erdos132.PrimePowerChart
