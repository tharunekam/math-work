import Init

namespace MO515077.PrincipalTraceDivisors

/-- The pair of signed trace/divisor conditions for a principal lift. -/
theorem trace_divisors {n e x y q r : Int} (hn : n ≠ 0) (he : e*e=1) :
    ((e+n*x)*(e+n*y) - (n*q)*(n*r) = 1) ↔
      ∃ k : Int, x+y=k*n ∧ q*r=x*y+e*k := by
  constructor
  · intro h
    have hfac : n * (e*(x+y)-n*(q*r-x*y)) = 0 := by grind
    have hc : e*(x+y)-n*(q*r-x*y)=0 :=
      (Int.mul_eq_zero.mp hfac).resolve_left hn
    refine ⟨e*(q*r-x*y), ?_, ?_⟩ <;> grind
  · rintro ⟨k,h1,h2⟩
    grind

theorem principal_trace {n e x y k : Int} (h : x+y=k*n) :
    (e+n*x)+(e+n*y)=2*e+k*n*n := by grind

/-- For M=eI+nX, tr X=kn and det X=−ek imply X²=k*nX+ekI.
Thus k*M=X² even when the index of the trace stratum is not one. -/
theorem square_root_coordinates {n e x y q r k : Int}
    (h : x+y=k*n) (hd : q*r=x*y+e*k) :
    x*x+q*r = k*(e+n*x) ∧ x*q+q*y=k*(n*q) ∧
      r*x+y*r=k*(n*r) ∧ r*q+y*y=k*(e+n*y) := by
  exact ⟨by grind,by grind,by grind,by grind⟩

/-- A positive hyperbolic trace has no triangular representative. -/
theorem nonzero_factor_product {n e x y q r k : Int}
    (he : e*e=1) (h : x+y=k*n) (hd : q*r=x*y+e*k)
    (htr : 2 < 2*e+k*n*n) : q*r ≠ 0 := by
  intro hz
  have done : (e+n*x)*(e+n*y)=1 := by grind
  have hsum := principal_trace (e:=e) h
  have um : 1 < e+n*x ∨ 1 < e+n*y := by omega
  rcases um with hx | hy
  · have heq := Int.eq_one_of_mul_eq_one_right (by omega : 0 ≤ e+n*x) done
    omega
  · have heq := Int.eq_one_of_mul_eq_one_left (by omega : 0 ≤ e+n*y) done
    omega

end MO515077.PrincipalTraceDivisors

#print axioms MO515077.PrincipalTraceDivisors.trace_divisors
#print axioms MO515077.PrincipalTraceDivisors.principal_trace
#print axioms MO515077.PrincipalTraceDivisors.square_root_coordinates
#print axioms MO515077.PrincipalTraceDivisors.nonzero_factor_product

