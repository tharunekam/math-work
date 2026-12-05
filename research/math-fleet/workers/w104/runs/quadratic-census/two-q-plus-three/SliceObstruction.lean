prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W104.NormSlice
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- A repeated cubic value on two distinct slices gives the quadratic relation. -/
theorem cubic_pair {b c : K} (hd : b ≠ c) (h : b^3+b=c^3+c) :
    b^2+b*c+c^2+1=0 := by
  have fact : (b-c)*(b^2+b*c+c^2+1)=0 := by grind
  rcases Field.of_mul_eq_zero fact with h | h
  · have : b=c := by grind
    exact (hd this).elim
  · exact h

/-- The candidate adjoint intersection would force a root in the zero slice. -/
theorem adjoint_obstruction {b c : K} (h : b^2+b*c+c^2+1=0)
    (hb : b ≠ 0) (h1 : b ≠ 1) : b+c ≠ (b+1)^2 := by
  intro he
  have hc : c = b^2+b+1 := by grind
  rw [hc] at h
  have hp : b * (b+1)^3 = 0 := by grind
  rcases Field.of_mul_eq_zero hp with hz | hz
  · exact hb hz
  · have ht : (b+1)*((b+1)*(b+1))=0 := by grind
    rcases Field.of_mul_eq_zero ht with hh | hh
    · apply h1; grind
    · rcases Field.of_mul_eq_zero hh with hh | hh <;> apply h1 <;> grind

/-- The reciprocal weights of a split cubic sum to zero. The products are
    supplied as unit equations so this statement works with arbitrary weights. -/
theorem weights_sum {b c d u v w : K} (hd : d=b+c)
    (h : b^2+b*c+c^2+1=0)
    (hu : (b+1)*u=1) (hv : (c+1)*v=1) (hw : (d+1)*w=1) :
    u+v+w=0 := by
  have e : (c+1)*(d+1)+(b+1)*(d+1)+(b+1)*(c+1)=0 := by grind
  calc
    u+v+w = u*((c+1)*v)*((d+1)*w) + ((b+1)*u)*v*((d+1)*w) +
        ((b+1)*u)*((c+1)*v)*w := by rw [hu,hv,hw]; grind
    _ = ((c+1)*(d+1)+(b+1)*(d+1)+(b+1)*(c+1))*(u*v*w) := by grind
    _ = 0 := by rw [e]; grind

/-- Multiply an actual affine real slice by its reciprocal fourth power. -/
theorem scaled_slice {b u e R U : K} (hu : (b+1)*u=1)
    (hr : R=e^2*b^4+(b+1)^2 + (U^2+(b+1)^2*U)) :
    u^4*R=e^2*(1+u)^4+u^2+(u^2*U)^2+u^2*U := by
  have hb : b*u=1+u := by grind
  calc
    u^4*R = e^2*(b*u)^4 + ((b+1)*u)^2*u^2 + (u^2*U)^2 + ((b+1)*u)^2*u^2*U := by
      rw [hr]
      grind
    _ = _ := by rw [hu,hb]; grind

/-- Three simultaneous real slices force η² to be an Artin–Schreier value.
    This contradicts the trace-one condition defining the quadratic extension. -/
theorem triple_obstruction {u v w x y z eta R : K} (hs : u+v+w=0)
    (hu : u^4*R = eta^2*(1+u)^4+u^2+x^2+x)
    (hv : v^4*R = eta^2*(1+v)^4+v^2+y^2+y)
    (hw : w^4*R = eta^2*(1+w)^4+w^2+z^2+z) :
    eta^2=(x+y+z)^2+(x+y+z) := by
  have hw' : w=u+v := by grind
  rw [hw'] at hw
  grind

/-- The trace-one parameter of a quadratic extension prohibits a common
    real output above all three roots of a nonzero split cubic. -/
theorem no_three_slices {b c d u v w e R X Y Z : K}
    (he : ∀ a : K, e^2 ≠ a^2+a)
    (hbc : b ≠ c) (hpoly : b^3+b=c^3+c) (hd : d=b+c)
    (hu : (b+1)*u=1) (hv : (c+1)*v=1) (hw : (d+1)*w=1)
    (hx : R=e^2*b^4+(b+1)^2 + (X^2+(b+1)^2*X))
    (hy : R=e^2*c^4+(c+1)^2 + (Y^2+(c+1)^2*Y))
    (hz : R=e^2*d^4+(d+1)^2 + (Z^2+(d+1)^2*Z)) : False := by
  have h := triple_obstruction (weights_sum hd (cubic_pair hbc hpoly) hu hv hw)
    (scaled_slice hu hx) (scaled_slice hv hy) (scaled_slice hw hz)
  exact he _ h

#print axioms scaled_slice
#print axioms no_three_slices
#print axioms cubic_pair
#print axioms adjoint_obstruction
#print axioms weights_sum
#print axioms triple_obstruction
end MathFleet.W104.NormSlice
