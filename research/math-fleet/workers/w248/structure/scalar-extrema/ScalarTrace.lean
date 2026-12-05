import Init

namespace MO515077.ScalarTrace

/-- Subtract two determinant-one expansions at the same scalar u.  The
parameters x,y are the traces of the two error matrices and a,b their
determinants.  The explicit quotient avoids a coprimality assumption. -/
theorem lift_trace_dvd (n u x y a b : Int)
    (hx : u*u + n*u*x + n*n*a = 1) (hy : u*u + n*u*y + n*n*b = 1) :
    n*n ∣ (2*u+n*x) - (2*u+n*y) := by
  refine ⟨u*(b-a)+u*y*(x-y)+n*b*(x-y), ?_⟩
  calc
    (2*u+n*x)-(2*u+n*y) = n*(x-y)*(u*u+n*u*y+n*n*b) := by rw [hy]; grind
    _ = u*((u*u+n*u*x+n*n*a)-(u*u+n*u*y+n*n*b)) +
        n*n*(u*(b-a)+u*y*(x-y)+n*b*(x-y)) := by grind
    _ = _ := by rw [hx, hy]; grind

/-- The four entries of the degree-two Cayley–Hamilton identity, expanded
over integers and using determinant one. -/
theorem square_from_trace (a b c d : Int) (det : a*d-b*c=1) :
    a*a+b*c = (a+d)*a-1 ∧ a*b+b*d=(a+d)*b ∧
    c*a+d*c=(a+d)*c ∧ c*b+d*d=(a+d)*d-1 ∧
    (a*a+b*c)+(c*b+d*d)=(a+d)*(a+d)-2 := by
  constructor
  · grind
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- If a determinant-one matrix is I modulo three then squaring it is
scalar modulo three times the trace, with the four integer quotients given
explicitly by the entries of its error at I. -/
theorem trace_level_scalar (a b c d p q r s : Int)
    (ha : a=1+3*p) (hb : b=3*q) (hc : c=3*r) (hd : d=1+3*s)
    (det : a*d-b*c=1) :
    (a*a+b*c)-((a+d)-1)=(3*(a+d))*p ∧
    (a*b+b*d)=(3*(a+d))*q ∧ (c*a+d*c)=(3*(a+d))*r ∧
    (c*b+d*d)-((a+d)-1)=(3*(a+d))*s := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := square_from_trace a b c d det
  rw [h₁,h₂,h₃,h₄]
  subst a; subst b; subst c; subst d
  grind

#print axioms lift_trace_dvd
#print axioms square_from_trace
#print axioms trace_level_scalar

end MO515077.ScalarTrace
