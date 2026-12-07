import Mathlib

namespace W9061577.NineFibers

def A {R : Type*} [CommRing R] (r : R) : R := 6*r^2-2
def K {R : Type*} [CommRing R] : R := 27*210768^2-4

theorem no_two_difference : ∀ r x : ZMod 8,
    x^3+6*A r*x-2*(A r)^3-K ≠ 0 := by decide +kernel

theorem disc_two_difference : ∀ r : ZMod 32,
    32*(A r)^3+(2*(A r)^3+K)^2=16 := by decide +kernel

theorem disc_three_difference : ∀ r : ZMod 27,
    32*(A r)^3+(2*(A r)^3+K)^2=9 := by decide +kernel

theorem diff_invariant_cross (X Y k : ℚ) :
    X*(32*Y+(2*Y+k)^2)-Y*(32*X+(2*X+k)^2)=(X-Y)*(k^2-4*X*Y) := by ring

theorem size (X k : ℚ) :
    (2*X+k)^2-8*k*X=(2*X-k)^2 := by ring

theorem sum_collision (j k N : ℤ) (h : j^3-j+k^3-k=N) :
    (j+k)*(3*(j-k)^2+(j+k)^2-4)=4*N := by linear_combination 4*h

theorem progression (j r N : ℤ)
    (h : (j-r)^3-(j-r)+j^3-j+(j+r)^3-(j+r)=N) :
    3*j*(j^2-1+2*r^2)=N := by linear_combination h

theorem exact_strip :
    (3:ℚ)-1/163 < 4*(1731/2000:ℚ)^2 ∧
    4*(13/15:ℚ)^2 < 3+1/163 ∧
    (13/15:ℚ)/(1731/2000:ℚ) < 164/163 := by norm_num

end W9061577.NineFibers
