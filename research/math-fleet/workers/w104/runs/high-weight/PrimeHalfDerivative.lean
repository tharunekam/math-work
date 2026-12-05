prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W104.PrimeHalfDerivative
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- For Q a power of two and nonzero x, x^(2Q-3) is (x^Q)^2/x^3.
    Here y is the conjugate x^Q. The identity clears both input denominators. -/
theorem cleared_numerator (x y : K) :
    (x+1)^3*y^2+x^3*(y+1)^2 =
      (x^2+x)^2+(x^2+x+1)*(x+y)^2 := by grind

/-- Relative trace of the Artin–Schreier parameter x²+x. -/
theorem relative_trace (x y : K) :
    (x^2+x)+(y^2+y)=(x+y)^2+(x+y) := by grind

omit [IsCharP K 2] in
private theorem cube_nonzero {x : K} (hx : x ≠ 0) : x^3 ≠ 0 := by
  intro h
  have h' : (x*x)*x=0 := by grind
  rcases Field.of_mul_eq_zero h' with h2 | h1
  · rcases Field.of_mul_eq_zero h2 with e | e <;> exact hx e
  · exact hx h1

/-- Exact derivative formula at all inputs except zero and one. -/
theorem derivative (x y : K) (hx : x ≠ 0) (hx1 : x+1 ≠ 0) :
    (y^2/x^3+(y+1)^2/(x+1)^3)*(x^2+x)^3 =
      (x^2+x)^2+(x^2+x+1)*(x+y)^2 := by
  have h0 := Field.mul_inv_cancel (cube_nonzero hx)
  have h1 := Field.mul_inv_cancel (cube_nonzero hx1)
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  calc
    _ = ((x^3*(x^3)⁻¹)*((x+1)^3*y^2))+
          (((x+1)^3*((x+1)^3)⁻¹)*(x^3*(y+1)^2)) := by grind
    _ = (x+1)^3*y^2+x^3*(y+1)^2 := by rw [h0,h1]; grind
    _ = _ := cleared_numerator x y

/-- After reciprocation, the derivative becomes a cubic polynomial in v. -/
theorem reciprocal_derivative {b u t v : K} (hu : u*v=1)
    (hb : b*u^3=u^2+(u+1)*t^2) :
    b=v+t^2*v^2*(1+v) := by
  calc
    b = b*(u*v)^3 := by rw [hu]; grind
    _ = (b*u^3)*v^3 := by grind
    _ = (u^2+(u+1)*t^2)*v^3 := by rw [hb]
    _ = (u*v)^2*v+t^2*v^2*((u*v)+v) := by grind
    _ = _ := by rw [hu]; grind

/-- Recover the conjugate by solving the inverse parameter equation. -/
theorem reciprocal_trace {u U v V t : K} (hu : u*v=1) (hU : U*V=1)
    (ht : u+U=t^2+t) : (v+V)=(t^2+t)*v*V := by
  calc
    v+V = v*(U*V)+(u*v)*V := by rw [hu,hU]; grind
    _ = (u+U)*v*V := by grind
    _ = (t^2+t)*v*V := by rw [ht]

#print axioms cleared_numerator
#print axioms relative_trace
#print axioms derivative
#print axioms reciprocal_derivative
#print axioms reciprocal_trace
end MathFleet.W104.PrimeHalfDerivative
