import Mathlib

namespace W122.OriginChart

/-- Minimal model and its ordered two-torsion roots. -/
theorem shifted_minimal_model (x : ℤ) :
    (x + 76) * (x - 28) * (x - 49) = x^3 - x^2 - 4480*x + 104272 := by
  ring

/-- Common factor in the exact divisor enumeration of possible origins. -/
theorem quotient_divisor (N D p k E : ℤ)
    (he : E = N-p*D*k) (hk : E ∣ k*(N-p*D)) :
    E ∣ N*(N-p*D) := by
  obtain ⟨s, hs⟩ := hk
  refine ⟨(N-p*D)+p*D*s, ?_⟩
  calc
    N*(N-p*D) = E*(N-p*D) + p*D*(k*(N-p*D)) := by rw [he]; ring
    _ = E*((N-p*D)+p*D*s) := by rw [hs]; ring

/-- Cleared ordinate identity for inverse points of the dual 2-isogeny. -/
theorem dual_preimage (L H z t : ℤ) (ht : t^2 = z^2 + L*z + H) :
    (L+2*z+2*t) * ((L+2*z+2*t-L)^2-4*H) = 4*z*(L+2*z+2*t)^2 := by
  linear_combination 4 * (L+2*z+2*t) * ht

/-- The doubled abscissa numerator in the generic split model. -/
theorem duplication_numerator (x p q : ℤ) :
    (3*x^2-2*(p+q)*x+p*q)^2 -
      4*x*(x-p)*(x-q)*(2*x-p-q) = (x^2-p*q)^2 := by
  ring

/-- Polynomial identity governing the critical points of a three-isogeny
    kernel quartic, stated as its exact finite-difference expansion. -/
theorem division_quartic_difference (s t A B C : ℤ) :
    ((s+t)^4+4*A*(s+t)^3+18*B*(s+t)^2+108*C*(s+t)) -
    (s^4+4*A*s^3+18*B*s^2+108*C*s) =
      t*(4*s^3+12*A*s^2+36*B*s+108*C) +
      t^2*(6*s^2+12*A*s+18*B) + t^3*(4*s+4*A) + t^4 := by
  ring

/-- All six positive square identities in the 21840f class. -/
theorem complete_class_ordinates :
    ((1+1)*(1+5)*(1+26) : ℤ) = 18^2 ∧
    ((1+4)*(1+5*4)*(1+26*4) : ℤ) = 105^2 ∧
    ((1+24)*(1+5*24)*(1+26*24) : ℤ) = 1375^2 ∧
    ((1+97)*(1+5*97)*(1+26*97) : ℤ) = 10962^2 ∧
    ((1+17480760)*(1+5*17480760)*(1+26*17480760) : ℤ) = 833320674911^2 ∧
    ((1+3*33)*(1+16*33)*(1+128*33) : ℤ) = 14950^2 := by
  norm_num

/-- Every positive square on the three multiple-input curves in the
    complete rank-three catalog. -/
theorem rank_three_ordinates :
    ((1+3)*(1+10*3)*(1+41*3) : ℤ) = 124^2 ∧
    ((1+44)*(1+10*44)*(1+41*44) : ℤ) = 5985^2 ∧
    ((1+168)*(1+10*168)*(1+41*168) : ℤ) = 44239^2 ∧
    ((1+4*3)*(1+17*3)*(1+65*3) : ℤ) = 364^2 ∧
    ((1+4*15)*(1+17*15)*(1+65*15) : ℤ) = 3904^2 ∧
    ((1+12*2)*(1+37*2)*(1+337*2) : ℤ) = 1125^2 ∧
    ((1+12*1344)*(1+37*1344)*(1+337*1344) : ℤ) = 19060033^2 := by
  norm_num

end W122.OriginChart
