import Mathlib

namespace W9061577.FixedSumParity

theorem pair (j r z N : ℚ)
    (h : (j+r)^3-(j+r)+(j-r)^3-(j-r)+z^3-z=N) :
    6*j*r^2=N-2*j^3+2*j-z^3+z := by linear_combination h

theorem scaled_model (j r z N a S : ℚ) (ha : 6*j=a^2*S)
    (h : 6*j*r^2=N-2*j^3+2*j-z^3+z) :
    (a*S^2*r)^2=(-S*z)^3-S^2*(-S*z)+S^3*(N-2*j^3+2*j) := by
  linear_combination S^3*h - S^3*r^2*ha

theorem doubled_numerator (S c z : ℚ) :
    ((-S*z)^2-(-S^2))^2-8*(S^3*c)*(-S*z)=S^4*((z^2+1)^2+8*c*z) := by ring

theorem doubled_denominator (a S r : ℚ) :
    4*(a*S^2*r)^2=4*a^2*S^4*r^2 := by ring

theorem even_chart : ∀ z c : ZMod 2, z=0 → (z^2+1)^2+8*c*z=1 := by decide +kernel

theorem odd_chart : ∀ z c : ZMod 8, z=1 ∨ z=3 ∨ z=5 ∨ z=7 →
    (z^2+1)^2+8*c*z=4 := by decide +kernel

end W9061577.FixedSumParity
