import OMAStatements.S_oeis_a087597

namespace A087597.LiftParity

/-- Exact triangular index shift, before taking a decimal modulus. -/
theorem triangular_lift (n t b : ℕ) :
    (n + 2*t*b)*(n + 2*t*b + 1)/2 =
      n*(n+1)/2 + t*b*(2*n+1) + 2*t^2*b^2 := by
  have h : (n + 2*t*b)*(n + 2*t*b + 1) =
      n*(n+1) + 2*(t*b*(2*n+1) + 2*t^2*b^2) := by ring
  rw [h]
  omega

/-- With odd denominator, a long-division digit and the next remainder
    have the same parity. -/
theorem remainder_parity (D r a s : ℕ) (hD : D % 2 = 1)
    (h : 10*r = D*a+s) : s % 2 = a % 2 := by
  have hd : D = 2*(D/2)+1 := by omega
  rw [hd, add_mul, one_mul, mul_assoc] at h
  omega

/-- Two consecutive representatives of an odd-modulus residue class
    cannot have the same parity. -/
theorem opposite_parity (a B : ℕ) (hB : B % 2 = 1) :
    (a+B)%2 ≠ a%2 := by
  omega

end A087597.LiftParity

#print axioms A087597.LiftParity.triangular_lift
#print axioms A087597.LiftParity.remainder_parity
#print axioms A087597.LiftParity.opposite_parity
