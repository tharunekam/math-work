import Mathlib

namespace MO460505.SaturationSlopeMoments

/-- The entrywise identity relating the two diagonal slope moments. -/
theorem opposite_moment_entry (a b c d : ZMod 3) :
    (a+b)*(c+d)+(a-b)*(c-d)=2*(a*c+b*d) := by
  ring

/-- An affine line's quadratic moment does not depend on its base point. -/
theorem affine_line_entry :
    ∀ p q u v : ZMod 3,
    p*q+(p+u)*(q+v)+(p+2*u)*(q+2*v)=2*u*v := by
  decide

/-- The singleton and doubled parallel lines have cancelling moments. -/
theorem parallel_line_cancellation (x : ZMod 3) : x+2*x=0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  calc
    x+2*x = 3*x := by ring
    _ = 0 := by rw [h, zero_mul]

/-- The normalized triangle has nonzero first diagonal moment. -/
theorem triangle_diagonal_nonzero :
    ((0 : ZMod 3)^2+2^2+2^2)+2*(1^2+1^2+2^2) ≠ 0 := by
  decide

/-- Once D=45 is ruled out, the class partition rules out D=44 too. -/
theorem endpoint_bound (n1 n2 n3 D : ℤ)
    (h1 : 0≤n1) (h2 : 0≤n2) (h3 : 0≤n3)
    (ht : n1+2*n2+3*n3=45) (hd : D=n2+3*n3)
    (hn : D≠45) : D≤43 := by
  omega

end MO460505.SaturationSlopeMoments

#print axioms MO460505.SaturationSlopeMoments.opposite_moment_entry
#print axioms MO460505.SaturationSlopeMoments.affine_line_entry
#print axioms MO460505.SaturationSlopeMoments.parallel_line_cancellation
#print axioms MO460505.SaturationSlopeMoments.triangle_diagonal_nonzero
#print axioms MO460505.SaturationSlopeMoments.endpoint_bound
