import Mathlib

namespace W9061577.RatioDiagonal

def D : ℚ := 299856261311

theorem model (x y : ℚ) (h : (8*y+4)^2=(4*x)^3-432*D^2) :
    y^2+y=x^3-606917997770022329211367 := by
  unfold D at h
  linear_combination h/64

theorem moment (u v k : ℚ) (hb : u+v ≠ 0)
    (h : u^3+v^3=D*k^3) :
    (u^3+v^3)/(u+v)^3 = (3*D*k/(u+v))^3/(27*D^2) := by
  rw [h]
  unfold D
  field_simp [hb] <;> ring

theorem finite_five :
    (∀ w : ZMod 5, w^3+3*w+3 ≠ 0) ∧
    (∀ z : ZMod 5, z^3-z+210768 ≠ 0) ∧
    (∀ x : ZMod 5, x^3+2=0 → x=2) := by decide +kernel

theorem diagonal_seed :
    (49953 : ℤ)^3+(-27934 : ℤ)^3=(299856261311 : ℤ)*7^3 := by norm_num

end W9061577.RatioDiagonal
