import Mathlib

/-! Arithmetic component of the odd-offset tail collision formula.
The orbit partition and finite-field graph realization are separate obligations. -/
namespace Erdos552.OddTailOrbit

theorem complement_capacity (h L d E n1 n2 n3 P : ℤ)
    (hL : h = L+d) (hE : E = n1)
    (hd : d = n1+2*n2+3*n3) (hP : P = n2+3*n3) :
    2*h-2*L-2*E = 4*P-6*n3 := by omega

theorem tail_signed_sum (p r s t : ℤ)
    (hr : p < 3*r) (hs : p < 3*s) (ht : p < 3*t)
    (hr' : 2*r < p) (hs' : 2*s < p) (ht' : 2*t < p) :
    p < r+s+t ∧ r+s+t < 2*p ∧
      0 < r+s-t ∧ r+s-t < p := by omega

theorem odd_norm (u v : ℤ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    (u^2+u*v+v^2) % 2 = 1 := by
  simp [pow_two, Int.add_emod, Int.mul_emod, hu, hv]

theorem minus_to_plus (u v : ℤ) :
    u^2-u*v+v^2 = u^2+u*(v-u)+(v-u)^2 := by ring

theorem threshold_bound (a b p : ℤ) (hab : a < b)
    (hp : p = a^2+a*b+b^2) :
    3*(a+b)^2 < 4*p := by
  have hpos : 0 < (b-a)^2 := sq_pos_of_pos (sub_pos.mpr hab)
  nlinarith only [hp, hpos]

end Erdos552.OddTailOrbit

#print axioms Erdos552.OddTailOrbit.complement_capacity
#print axioms Erdos552.OddTailOrbit.tail_signed_sum
#print axioms Erdos552.OddTailOrbit.odd_norm
#print axioms Erdos552.OddTailOrbit.minus_to_plus
#print axioms Erdos552.OddTailOrbit.threshold_bound
