import Mathlib.Tactic

namespace Fleet661

/-- Multiplying by a Gaussian integer multiplies the squared radius by its norm. -/
theorem normRectangle_mul_norm (a b x y : ℤ) :
    (a*x-b*y)^2 + (a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

/-- Reducing the ratio of two diagonal sums transports them to the same vector. -/
theorem normRectangle_reduced_transport (sx sy tx ty gx gy ux uy vx vy : ℤ)
    (hsx : sx = gx*ux-gy*uy) (hsy : sy = gx*uy+gy*ux)
    (htx : tx = gx*vx-gy*vy) (hty : ty = gx*vy+gy*vx) :
    vx*sx-vy*sy = ux*tx-uy*ty ∧ vx*sy+vy*sx = ux*ty+uy*tx := by
  rw [hsx, hsy, htx, hty]
  constructor <;> ring

/-- Eliminate the rotation denominator from the two exact side and label budgets. -/
theorem normRectangle_radius_product (C M D X L : ℤ)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hC : C ≤ 4*X*D) (hD : M*D ≤ L) (hL : L ≤ 4*X) :
    C*M ≤ 16*X^2 := by
  have hx4 : 0 ≤ 4*X := by omega
  calc
    C*M ≤ (4*X*D)*M := mul_le_mul_of_nonneg_right hC hM
    _ = (4*X)*(M*D) := by ring
    _ ≤ (4*X)*L := mul_le_mul_of_nonneg_left hD hx4
    _ ≤ (4*X)*(4*X) := mul_le_mul_of_nonneg_left hL hx4
    _ = 16*X^2 := by ring

/-- A clean rectangle below the unit-rotation radius threshold requires nonunit denominator. -/
theorem normRectangle_nonunit_needed (C X D : ℤ)
    (hX : 0 ≤ X) (hC : C ≤ 4*X*D) (hbad : 4*X < C) : 1 < D := by
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*X by omega)
  linarith

end Fleet661
