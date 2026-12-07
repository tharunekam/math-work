import Mathlib

namespace W9061577.Pair67

abbrev K := ZMod 13

def quartic (a b c d e s t : K) : K :=
  a*s^4 + b*s^3*t + c*s^2*t^2 + d*s*t^3 + e*t^4

def form (i : Fin 3) (s t : K) : K :=
  if i = 0 then quartic 6 7 3 6 6 s t
  else if i = 1 then quartic 2 8 2 6 10 s t
  else quartic 6 0 10 10 0 s t

def covariant (i : Fin 3) (s t : K) : K :=
  if i = 0 then quartic 10 0 7 0 10 s t
  else if i = 1 then quartic 12 4 9 0 0 s t
  else quartic 3 9 4 4 3 s t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem all_charts :
    ∀ (i : Fin 3) (s t w : K), (s ≠ 0 ∨ t ≠ 0) → form i s t = w^2 →
      (form i s t = 0 ∧ covariant i s t ≠ 0) ∨
      (form i s t ≠ 0 ∧ covariant i s t = 0) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem affine_double :
    ∀ (x y u : K), y^2 = x^3-x → y ≠ 0 →
      4*y^2*(u+2*x) = (3*x^2-1)^2 → u = 0 := by
  decide

theorem point_over_zero (y : K) (hy : y^2 = 0) : y = 0 := by
  have h : y * y = 0 := by simpa only [pow_two] using hy
  exact (mul_eq_zero.mp h).elim id id

theorem residue_of_model :
    (-36*(67 : K)^2 = -1) ∧
    (216*(67 : K)^3*(210768-2*(67 : K)^3+2*67) = 0) := by
  decide

theorem representative_reduction :
    (4468085274774 : K) ≠ 0 ∧ (124121881 : K) = 0 := by
  decide

end W9061577.Pair67
