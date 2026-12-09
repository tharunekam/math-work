import Mathlib

namespace Fleet661

/-- Algebraic cancellation in the adjacent-line construction, research only. -/
theorem orbit_adjacent_cancel (a b c d l : ℝ) (hl : l ≠ 0)
    (h : 2*l*(c*(a+b)+d*(b-a))+2*l^2*(a^2+b^2)
      = 2*l*(a^2+b^2)) :
    c*(a+b)+d*(b-a) = (1-l)*(a^2+b^2) := by
  have hz : l * (c*(a+b)+d*(b-a)-(1-l)*(a^2+b^2)) = 0 := by
    nlinarith [h]
  have he := (mul_eq_zero.mp hz).resolve_left hl
  linarith

/-- Research only: split-coordinate dot-product cancellation in a field. -/
theorem orbit_pin_only_split_cancel {F : Type*} [Field F]
    (u v x y : F) (hu : u = 0) (hv : v ≠ 0)
    (h : u*y+v*x = 0) : x = 0 := by
  rw [hu, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hv

/-- Research only: pairwise label budget implies a quadratic bound. -/
theorem orbit_pair_budget (n t k : ℕ) (hn : n = 4*t)
    (h : 12*t ≤ k*(k-1)) : 3*n ≤ k*(k-1) := by
  rw [hn]
  omega

end Fleet661
