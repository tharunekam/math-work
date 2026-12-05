import Init

namespace MathFleet.W104.CyclicSextic
open Lean.Grind
variable {R : Type} [CommRing R] [IsCharP R 2]

theorem cyclic_quartic {a C B b : R}
    (hc : a^3 + (C^2+B*C+B^2)*a + B*(C^2+B*C+B^2) = 0)
    (hb : a^2 = C*a + B*b) :
    B^2 * (b^2 + C*b + B*(a+b)) = 0 := by
  have h4 := congrArg (fun x : R => a*x) hc
  have h2 := congrArg (fun x : R => x^2) hb
  have hB := congrArg (fun x : R => (B*C+B^2)*x) hb
  grind

theorem third_successor {a b C B : R}
    (ha : a^2=C*a+B*b) (hb : b^2=C*b+B*(a+b)) :
    (a+b)^2=C*(a+b)+B*a := by grind

theorem derivative_cancellation {a b C B s : R}
    (ha : a^2=C*a+B*b) (hb : b^2=C*b+B*(a+b))
    (hB : B=(s+1)*C) (hC : (s^2+s+1)*C=s) :
    (s+1)*a^2+s*b+b^2=0 := by
  rw [ha,hb,hB]
  have h := congrArg (fun x : R => x*b) hC
  grind

theorem norm_shift {n s S : R}
    (h : n^2+(s+1)*n+(s+1)^2+S=0) :
    (n+s+1)^3+S*(n+s+1)=n^3+S*n := by
  have hz := congrArg (fun x : R => (s+1)*x) h
  grind

theorem quadratic_trace_transfer (u v : R) :
    (v+v^2)*u+v^2*(u^2+u) = (v*u)^2+v*u := by grind

theorem normalized_derivative {a b z s n : R} (hc : (s+1)*a^2+s*b+b^2=0) :
    (a^2+z^2)*(b^2+s*b+n) + (a^2+(z+1)^2)*(b^2+s*b+n+s+1)
      = (s+1)*z^2+n+s+1 := by grind

theorem cubic_numerator (t s : R) :
    t^3+(s^2+s+1)*t+(s+1)*(s^2+s+1)=t^3+(s^2+s+1)*t+s^3+1 := by grind

#print axioms cyclic_quartic
#print axioms third_successor
#print axioms derivative_cancellation
#print axioms norm_shift
#print axioms quadratic_trace_transfer
#print axioms normalized_derivative
#print axioms cubic_numerator
end MathFleet.W104.CyclicSextic
