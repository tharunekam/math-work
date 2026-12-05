import OMAStatements.S_oeis_a087597

namespace A087597.MovingCRT

/-- The centered-index affine relation gives an exact difference of twice
    the triangular numbers, for either choice of sign. -/
theorem mixed_shift (n j a M e : ℤ) (he : e = 1 ∨ e = -1)
    (h : 2*j+1 = e*(2*n+1)+2*a*M) :
    j*(j+1)-n*(n+1) = e*a*M*(2*n+1)+a^2*M^2 := by
  have hs := congrArg (fun z : ℤ => z^2) h
  rcases he with rfl | rfl <;> nlinarith only [hs]

/-- Exact equation after shortening a decimal input with a zero suffix.
    The assumptions are the two ordinary triangularity equalities. -/
theorem scaled_difference (n j a M e x g : ℤ) (he : e = 1 ∨ e = -1)
    (h : 2*j+1 = e*(2*n+1)+2*a*M)
    (hm : n*(n+1) = 10*M*x) (hd : j*(j+1) = M*g)
    (hM : M ≠ 0) :
    g = 10*x + e*a*(2*n+1) + a^2*M := by
  have hs := mixed_shift n j a M e he h
  have hz : M*(g-(10*x+e*a*(2*n+1)+a^2*M)) = 0 := by
    linear_combination hs - hd + hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hM)

end A087597.MovingCRT

#print axioms A087597.MovingCRT.mixed_shift
#print axioms A087597.MovingCRT.scaled_difference
