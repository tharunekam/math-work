import Mathlib

namespace Erdos552

/-- A marked quotient block cannot have an isolated half-count of one. -/
theorem marked_lift_isolated_half_count
    (bEven bBelow bAbove bNextEven bNextAbove : ℕ)
    (h₁ : 1 = 2 * bEven + bBelow + bAbove)
    (h₂ : 0 = 2 * bNextEven + bAbove + bNextAbove) :
    bEven + bAbove = 0 := by
  omega

/-- The even powers of a rank-excess initial segment determine its length. -/
theorem marked_lift_even_index (m j : ℕ)
    (hlo : 2 * j ≤ m) (hhi : m < 2 * (j + 1)) :
    m = 2 * j ∨ m = 2 * j + 1 := by
  omega

/-- A scalar square-zero alternating self-adjoint operator on a symplectic
plane is zero. The three entry constraints come from alternation. -/
theorem marked_lift_plane_zero {K : Type*} [Field K]
    (a b c d : K) (hb : b = 0) (hc : c = 0) (hd : d = a)
    (hs : a * a + b * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a * a = 0 := by simpa [hb, hc] using hs
  have hz : a = 0 := (mul_eq_zero.mp ha).elim id id
  exact ⟨hz, hb, hc, hd.trans hz⟩

end Erdos552

#print axioms Erdos552.marked_lift_isolated_half_count
#print axioms Erdos552.marked_lift_even_index
#print axioms Erdos552.marked_lift_plane_zero
