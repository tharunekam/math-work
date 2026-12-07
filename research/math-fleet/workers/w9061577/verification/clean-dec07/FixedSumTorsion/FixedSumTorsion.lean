import Mathlib

namespace W9061577.FixedSumTorsion

theorem two_root (j z N : ℚ) (h : z^3-z=N-2*j^3+2*j) :
    2*j^3+z^3-2*j-z=N := by linear_combination h

theorem abscissa_zero (t c x : ℚ) (ht : t≠0) (h : x^3-t^2*x+t^3*c=0) :
    (-x/t)^3-(-x/t)=c := by
  have hi : t^3*((-x/t)^3-(-x/t)-c)=-(x^3-t^2*x+t^3*c) := by
    field_simp [ht]
    ring
  rw [h, neg_zero] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ ht))

theorem division_quartic (t d c : ℚ) :
    3*(t*d)^4+6*(-t^2)*(t*d)^2+12*(t^3*c)*(t*d)-(-t^2)^2 =
      t^4*(3*d^4-6*d^2+12*c*d-1) := by ring

theorem four_divides_c : ∀ j : ZMod 4, 210768-2*j^3+2*j=0 := by decide +kernel

theorem disc_two : ∀ z : ZMod 8, 27*(4*z)^2-4=4 := by decide +kernel

theorem disc_three : ∀ c : ZMod 3, 27*c^2-4≠0 := by decide +kernel

theorem quartic_dyadic : ∀ a b c : ZMod 8,
    (a=1 ∨ a=3 ∨ a=5 ∨ a=7 ∨ b=1 ∨ b=3 ∨ b=5 ∨ b=7) →
    3*a^4-6*a^2*b^2+24*c*a*b^3-b^4≠0 := by decide +kernel

theorem ratio_invariant (t c : ℚ) (ht : t≠0) (hc : 27*c^2-4≠0) :
    6912*(-t^2)^3/(4*(-t^2)^3+27*(t^3*c)^2) = -6912/(27*c^2-4) := by
  have hi : 4*(-t^2)^3+27*(t^3*c)^2=t^6*(27*c^2-4) := by ring
  rw [hi]
  field_simp [ht,hc]

#print axioms abscissa_zero
#print axioms quartic_dyadic
#print axioms ratio_invariant

end W9061577.FixedSumTorsion
