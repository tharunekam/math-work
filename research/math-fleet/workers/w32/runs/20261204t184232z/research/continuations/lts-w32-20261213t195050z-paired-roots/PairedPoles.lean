import Mathlib

namespace W32PairedPoles

theorem cubic_pair (u v d : ℤ) (h : u^2+u*v+v^2=3*d^2) :
    u^3-3*d^2*u=v^3-3*d^2*v := by
  have hh : u^2+u*v+v^2-3*d^2=0 := by linarith
  calc
    u^3-3*d^2*u = (v^3-3*d^2*v)+(u-v)*(u^2+u*v+v^2-3*d^2) := by ring
    _ = v^3-3*d^2*v := by rw [hh]; ring

theorem cubic_factor (x a d : ℤ) :
    (x-a)*(x^2+a*x+a^2-3*d^2) =
      x^3-3*d^2*x-(a^3-3*d^2*a) := by ring

theorem norm_flip (x y a c : ℤ) :
    (x*a-y*c)^2+(x*c+y*a)^2 =
    (x*a+y*c)^2+(-x*c+y*a)^2 := by ring

theorem real_part_flip (x y a b c : ℤ) :
    x*(a*b+c^2)-y*(c*(b-a)) -
    (x*(a*b+c^2)+y*(c*(b-a))) = -2*c*(b-a)*y := by ring

theorem entropy_gap_integer :
    (4:ℕ)^50*9^9*91^91*5^50 < 11^50*100^100 := by norm_num

theorem constant_weight_cap (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : m*(m-1)*n/6 ≤ 2*m^2*n*(9/100)*(91/100)) :
    m ≤ 59 := by
  by_contra! hh
  have hp : 0 < (m*n)*((m-1)/6-2*m*(9/100)*(91/100)) :=
    mul_pos (mul_pos hm hn) (by linarith)
  nlinarith

theorem weighted_energy_factor (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/4) :
    t+(11/5)*((2+t)^2/9-t) ≤ 44/45 := by
  nlinarith [mul_nonneg ht (show 0 ≤ 10-11*t by linarith)]

end W32PairedPoles
