import Mathlib

namespace Fleet661

theorem ladder_same_row_even_odd (j k b : ℤ)
    (hj : j % 2 = 0) (hk : k % 2 = 1) :
    (j-k)^2 + (j%2*b-k%2*b)^2 = (j-k)^2+b^2 := by
  rw [hj, hk]
  ring

theorem ladder_same_row_odd_even (j k b : ℤ)
    (hj : j % 2 = 1) (hk : k % 2 = 0) :
    (j-k)^2 + (j%2*b-k%2*b)^2 = (j-k)^2+b^2 := by
  rw [hj, hk]
  ring

theorem ladder_cross_row (j k b c : ℤ) (h : j % 2 = k % 2) :
    (j-k)^2 + (j%2*b-(k%2*b+c))^2 = (j-k)^2+c^2 := by
  rw [h]
  ring

theorem ladder_collision_factor (j k b c : ℤ)
    (h : j^2+b^2=k^2+c^2) : (j-k)*(j+k)=(c-b)*(c+b) := by
  nlinarith

theorem ladder_collision_height_pos (j k b c : ℤ)
    (hb : 0 ≤ b) (hc : b < c)
    (h : j^2+b^2=k^2+c^2) : b+c ≤ j^2 := by
  have hgap : 0 ≤ c-b-1 := by omega
  have hsum : 0 ≤ c+b := by omega
  nlinarith [mul_nonneg hgap hsum, sq_nonneg k]

theorem ladder_collision_height_neg (j k b c : ℤ)
    (hc : 0 ≤ c) (hb : c < b)
    (h : j^2+b^2=k^2+c^2) : b+c ≤ k^2 := by
  have hgap : 0 ≤ b-c-1 := by omega
  have hsum : 0 ≤ b+c := by omega
  nlinarith [mul_nonneg hgap hsum, sq_nonneg j]

theorem ladder_knight_orthogonal (ux uy vx vy : ℝ)
    (h : (ux+vx)^2+(uy+vy)^2=(ux-vx)^2+(uy-vy)^2) :
    ux*vx+uy*vy=0 := by
  nlinarith

theorem ladder_trilateration_linear (x y a b c d : ℝ)
    (h₁ : (x-a)^2+(y-b)^2=(x-c)^2+(y-d)^2) :
    2*(c-a)*x+2*(d-b)*y=c^2+d^2-a^2-b^2 := by
  nlinarith

theorem ladder_scaled_collision_factor (a j k b c : ℝ)
    (h : (a*j)^2+b^2=(a*k)^2+c^2) :
    a^2*((j-k)*(j+k))=c^2-b^2 := by
  calc
    a^2*((j-k)*(j+k)) = (a*j)^2-(a*k)^2 := by ring
    _ = c^2-b^2 := by linarith

end Fleet661
