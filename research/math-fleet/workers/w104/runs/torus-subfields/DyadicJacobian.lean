prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas
import Init.Data.Nat.Lemmas

namespace MathFleet.W104.DyadicJacobian
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

theorem frobenius_sum (x y : K) (k : Nat) :
    (x+y)^(2^k)=x^(2^k)+y^(2^k) := by
  induction k with
  | zero => simp only [Nat.pow_zero, Lean.Grind.Semiring.pow_one]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, ih]
    grind

/-- After clearing the common pole denominators, the column determinant
for torus slope 2^j is (u+v)^(2^(j+1)). -/
theorem cleared_columns (u v : K) (j : Nat) :
    (v*(u+1))^(2^(j+1))+(u*(v+1))^(2^(j+1))=(u+v)^(2^(j+1)) := by
  rw [← frobenius_sum]
  have h : v*(u+1)+u*(v+1)=u+v := by grind
  rw [h]

/-- The derivative of the difference map for the entire dyadic direction
family has this numerator in split coordinates. -/
theorem cleared_jacobian (u v : K) (j : Nat) :
    ((v*(u+1))^(2^(j+1))+(u*(v+1))^(2^(j+1))) *
      (v*(u+1)+u*(v+1))=(u+v)^(2^(j+1)+1) := by
  rw [cleared_columns]
  have h : v*(u+1)+u*(v+1)=u+v := by grind
  rw [h]
  exact (Lean.Grind.Semiring.pow_succ _ _).symm

#print axioms frobenius_sum
#print axioms cleared_columns
#print axioms cleared_jacobian
end MathFleet.W104.DyadicJacobian
