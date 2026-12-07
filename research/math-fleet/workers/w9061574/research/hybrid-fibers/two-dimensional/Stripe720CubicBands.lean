import Mathlib

namespace Erdos203Work.CubicBands

variable {R : Type*} [CommRing R]

/-- A zero of `2 X³ + 1` gives an explicit cube root of two. -/
theorem root_of_first (y : R) (h : 2 * y ^ 3 + 1 = 0) :
    (2 * y ^ 2) ^ 3 = 2 := by
  linear_combination (4 * y ^ 3 - 2) * h

/-- A zero of `4 X³ + 1` gives an explicit cube root of two. -/
theorem root_of_second (y : R) (h : 4 * y ^ 3 + 1 = 0) :
    (-2 * y) ^ 3 = 2 := by
  linear_combination -2 * h

private theorem factor_term (x : R) (s t r : ℕ) :
    (2 : R) ^ (3 * s + r) * 3 ^ (720 * t) * x ^ 3 =
      2 ^ r * (2 ^ s * 3 ^ (240 * t) * x) ^ 3 := by
  rw [show 3 * s = s * 3 by omega,
      show 720 * t = (240 * t) * 3 by omega, pow_add, pow_mul, pow_mul]
  ring

/-- In every residue ring, a divisor on either nonzero horizontal band of
the 720 stripe for a cubic multiplier forces two itself to be a cube. -/
theorem two_is_cube (s t r : ℕ) (x : R) (hr : r = 1 ∨ r = 2)
    (h : (2 : R) ^ (3 * s + r) * 3 ^ (720 * t) * x ^ 3 + 1 = 0) :
    ∃ w : R, w ^ 3 = 2 := by
  rw [factor_term] at h
  let y : R := 2 ^ s * 3 ^ (240 * t) * x
  rcases hr with rfl | rfl
  · refine ⟨2 * y ^ 2, root_of_first y ?_⟩
    simpa [y] using h
  · refine ⟨-2 * y, root_of_second y ?_⟩
    norm_num [y] at h ⊢
    exact h

end Erdos203Work.CubicBands
