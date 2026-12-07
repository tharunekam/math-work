import Mathlib

namespace W9061577.FrobenianSupport

def value (x : ℤ) : ℤ := x^3-x

theorem pair_factor (x y : ℤ) :
    value x + value y = (x+y)*(x^2-x*y+y^2-1) := by
  unfold value
  ring

theorem pair_divides (x y z N : ℤ) (h : value x+value y+value z=N) :
    x+y ∣ value z-N := by
  refine ⟨-(x^2-x*y+y^2-1), ?_⟩
  nlinarith only [h,pair_factor x y]

theorem divisor_support (x y z N d : ℤ) (h : value x+value y+value z=N)
    (hd : d ∣ x+y) : d ∣ value z-N :=
  dvd_trans hd (pair_divides x y z N h)

theorem common_divisor_support (x y z N d : ℤ) (h : value x+value y+value z=N)
    (hx : d ∣ x) (hy : d ∣ y) : d ∣ value z-N :=
  divisor_support x y z N d h (dvd_add hx hy)

theorem seven_no_root : ∀ z : ZMod 7, z^3-z-(210768 : ZMod 7) ≠ 0 := by decide

theorem discriminant : (4 : ℤ)-27*210768^2 = -1199425045244 := by norm_num

end W9061577.FrobenianSupport
