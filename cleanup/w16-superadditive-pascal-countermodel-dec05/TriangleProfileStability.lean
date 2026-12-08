import Mathlib

namespace W16TriangleProfile

/-- Scalar reconstruction from the triangle support-cell incidence equations. -/
theorem reconstruction
    (n T s t x0 x1 x2 x3 x12 x13 x23 d1 d2 d3 q1 q2 q3
      a b c : ℤ)
    (hn : n = 4*T+5-s)
    (hd1 : 2*d1 = n-1+q1) (hd2 : 2*d2 = n-1+q2)
    (hd3 : 2*d3 = n-1+q3)
    (h12 : x12+t = T-a-1) (h13 : x13+t = T-b-1)
    (h23 : x23+t = T-c-1)
    (h1 : x1+x12+x13+t = d1-2)
    (h2 : x2+x12+x23+t = d2-2)
    (h3 : x3+x13+x23+t = d3-2)
    (h0 : x0+x1+x2+x3+x12+x13+x23+t = n-3) :
    x12-(T-1-t) = -a ∧ x13-(T-1-t) = -b ∧ x23-(T-1-t) = -c ∧
    2*(x1-(2+t)) = q1-s+2*a+2*b ∧
    2*(x2-(2+t)) = q2-s+2*a+2*c ∧
    2*(x3-(2+t)) = q3-s+2*b+2*c ∧
    2*(x0-(T-1-t)) = s-q1-q2-q3-2*a-2*b-2*c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Integer absolute-error estimate; independent of graph definitions. -/
theorem local_error
    (s a b c q1 q2 q3 e0 e1 e2 e3 : ℤ)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : 2*e1 = q1-s+2*a+2*b)
    (h2 : 2*e2 = q2-s+2*a+2*c)
    (h3 : 2*e3 = q3-s+2*b+2*c)
    (h0 : 2*e0 = s-q1-q2-q3-2*a-2*b-2*c) :
    |e0|+|e1|+|e2|+|e3|+a+b+c ≤ 4*(a+b+c)+|q1|+|q2|+|q3|+2*s := by
  have p1 := le_abs_self q1
  have p2 := le_abs_self q2
  have p3 := le_abs_self q3
  have m1 := neg_le_abs q1
  have m2 := neg_le_abs q2
  have m3 := neg_le_abs q3
  have z1 : 2*|e1| ≤ |q1|+s+2*a+2*b := by
    rcases le_total 0 e1 with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have z2 : 2*|e2| ≤ |q2|+s+2*a+2*c := by
    rcases le_total 0 e2 with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have z3 : 2*|e3| ≤ |q3|+s+2*b+2*c := by
    rcases le_total 0 e3 with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have z0 : 2*|e0| ≤ s+|q1|+|q2|+|q3|+2*a+2*b+2*c := by
    rcases le_total 0 e0 with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  omega

end W16TriangleProfile

#print axioms W16TriangleProfile.reconstruction
#print axioms W16TriangleProfile.local_error
