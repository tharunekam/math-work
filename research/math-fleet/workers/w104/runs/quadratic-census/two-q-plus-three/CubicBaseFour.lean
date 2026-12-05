prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W104.CubicBaseFour
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- The increment-one derivative of x times two binary Frobenius conjugates. -/
def derivative (x s t : K) := (x+1)*(s+1)*(t+1)+x*s*t

/-- In the cubic permutation normal form, both nontrivial Frobenius
    exponents are odd. Translation by a base-four element c therefore
    translates the two conjugates by c². -/
theorem coset_difference {c x s t : K} (hc : c^4=c) :
    derivative (x+c) (s+c^2) (t+c^2) =
      derivative x s t+(c^2+c)*(s+t) := by
  unfold derivative
  grind

/-- A complete base-four coset gives a single derivative value precisely
    when the two conjugates of its base point coincide. -/
theorem primitive_shift_eq_iff {c x s t : K} (h : c^2+c=1) :
    derivative (x+c) (s+c^2) (t+c^2)=derivative x s t ↔ s=t := by
  have hc : c^4=c := by grind
  rw [coset_difference hc,h]
  constructor <;> intro e <;> grind

/-- The derivative restricted to conjugate equality becomes a Gold
    derivative; its fiber at one is given by s²=x. -/
theorem equal_conjugates_at_one {x s : K} :
    derivative x s s=1 ↔ s^2=x := by
  unfold derivative
  constructor <;> intro h <;> grind

#print axioms coset_difference
#print axioms primitive_shift_eq_iff
#print axioms equal_conjugates_at_one
end MathFleet.W104.CubicBaseFour
