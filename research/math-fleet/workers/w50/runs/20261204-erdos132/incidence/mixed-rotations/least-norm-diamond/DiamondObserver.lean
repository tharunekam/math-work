import Mathlib

namespace Erdos132.DiamondObserver

variable {F : Type*} [Field F]

/-- Eliminate the common doubled direction and observer from its three pin rows. -/
theorem eliminate_three_pin_rows {X Y Z C D w T : F}
    (hsum : C + D = 1) (hprod : 3 * C * D = 1)
    (hx : (1 - X) * w + X * T = 1)
    (hy : (1 - Y) * w + Y * D * T = C)
    (hz : (1 - Z) * w + Z * C * T = D) :
    (1 - X) * (Z - Y) + 3 * (C - D) * (X - Y * Z) = 0 := by
  have hd : D = 1 - C := by linear_combination hsum
  subst D
  linear_combination
    -3 * ((1-Y)*Z*C - (1-Z)*Y*(1-C)) * hx +
    -3 * ((1-Z)*X - (1-X)*Z*C) * hy +
    -3 * ((1-X)*Y*(1-C) - (1-Y)*X) * hz -
    (1-X)*(Z-Y)*hprod

/-- The torus substitution has an integral, denominator-cleared form. -/
theorem cleared_root_relation {A B V s : F}
    (h : (1 - A*B) * (A*V - B*V) + s*(A*B - (B*V)*(A*V)) = 0) :
    A^2*B*V + B*V - A*B^2*V - A*V + s*A*B*(V^2-1) = 0 := by
  linear_combination -h

/-- A vanishing constant frequency forces a degenerate outer or inner chord. -/
theorem zero_frequency {X Y Z s : F}
    (h : (1-X)*(Z-Y) + s*(X-Y*Z) = 0) (hxy : X = Y*Z) :
    X = 1 ∨ Z = Y := by
  have hh : (1-X)*(Z-Y) = 0 := by rw [hxy] at h ⊢; simpa using h
  rcases mul_eq_zero.mp hh with h' | h'
  · left
    linear_combination -h'
  · right
    linear_combination h'

/-- Replacing the three pins by a small-circle observer gives four unit terms. -/
theorem small_circle_mobius {a X : F} (h : X*(1-2*a) = a-2) :
    a + 2*a*X - X - 2 = 0 := by
  linear_combination -h

/-- A diameter at most one third plus one third plus one third forces equality
    at every step in the real triangle-inequality estimate. -/
theorem three_thirds_saturated {u v w : ℝ}
    (hu : u ≤ 1/3) (hv : v ≤ 1/3) (hw : w ≤ 1/3)
    (h : 1 ≤ u+v+w) : u = 1/3 ∧ v = 1/3 ∧ w = 1/3 := by
  constructor
  · linarith
  constructor <;> linarith

theorem disjoint_equilateral_bound (outside blocks pins : ℕ)
    (size : outside ≤ 3 * blocks) (witness : blocks ≤ pins) (finitePins : pins ≤ 7) :
    4 + outside ≤ 25 := by omega

end Erdos132.DiamondObserver
