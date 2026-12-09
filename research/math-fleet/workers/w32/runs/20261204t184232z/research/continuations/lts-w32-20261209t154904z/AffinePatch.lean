import Mathlib

namespace Fleet661

/-- Collision in a scalar affine lattice forces a linear divisibility. -/
theorem affine_patch_collision_mod (M a b x y u v : ℤ) (hM : M ≠ 0)
    (h : (a+M*x)^2+(b+M*y)^2=(a+M*u)^2+(b+M*v)^2) :
    M ∣ 2*(a*(x-u)+b*(y-v)) := by
  have hz : M*(2*(a*(x-u)+b*(y-v))+M*(x^2+y^2-u^2-v^2))=0 := by
    linear_combination h
  have he := (mul_eq_zero.mp hz).resolve_left hM
  refine ⟨-(x^2+y^2-u^2-v^2), ?_⟩
  linear_combination he

/-- Bezout witnesses turn two linear congruences into determinant divisibility. -/
theorem affine_patch_det_mod (m a b x y u v r s t : ℤ)
    (hb : r*a+s*b+m*t=1)
    (hx : m ∣ a*x+b*y) (hy : m ∣ a*u+b*v) :
    m ∣ x*v-y*u := by
  rcases hx with ⟨k,hk⟩
  rcases hy with ⟨l,hl⟩
  refine ⟨r*(k*v-l*y)+s*(l*x-k*u)+t*(x*v-y*u), ?_⟩
  linear_combination (r*v-s*u)*hk+(s*x-r*y)*hl-(x*v-y*u)*hb

/-- Squares are congruent to their bases modulo two. -/
theorem affine_patch_square_even (x : ℤ) : (2:ℤ) ∣ x^2-x := by
  let k := x / 2
  have hx : x=2*k ∨ x=2*k+1 := by
    dsimp [k]
    omega
  rcases hx with hx | hx
  · refine ⟨2*k^2-k, ?_⟩
    rw [hx]
    ring
  · refine ⟨2*k^2+k, ?_⟩
    rw [hx]
    ring

/-- Odd half-modulus and odd vector parity force a fixed even difference coordinate. -/
theorem affine_patch_parity_x (r s t x y : ℤ)
    (h : (2*r)*x+(2*s+1)*y= -(2*t+1)*(x^2+y^2)) :
    (2:ℤ) ∣ x := by
  rcases affine_patch_square_even x with ⟨k,hk⟩
  rcases affine_patch_square_even y with ⟨l,hl⟩
  refine ⟨-r*x-s*y-t*(x^2+y^2)-k-l-y, ?_⟩
  linear_combination h-hk-hl

/-- Two vectors whose first coordinates are even have even determinant. -/
theorem affine_patch_even_det (x y u v : ℤ)
    (hx : (2:ℤ) ∣ x) (hu : (2:ℤ) ∣ u) : (2:ℤ) ∣ x*v-y*u := by
  rcases hx with ⟨k,hk⟩
  rcases hu with ⟨l,hl⟩
  refine ⟨k*v-y*l, ?_⟩
  rw [hk,hl]
  ring

/-- The dot equation constructs an exact equal norm in the translated lattice. -/
theorem affine_patch_translated_norm (M a b x y : ℤ)
    (h : 2*(a*x+b*y)= -M*(x^2+y^2)) :
    (a+M*x)^2+(b+M*y)^2=a^2+b^2 := by
  linear_combination M*h

end Fleet661
