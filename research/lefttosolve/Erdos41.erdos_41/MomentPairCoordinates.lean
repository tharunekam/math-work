module
prelude
public import Init
public import Init.Grind.Ring.Field
@[expose] public section

namespace Erdos41.MomentPairCoordinates
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

universe u
variable {K : Type u} [Field K]

def first (x y s t : K) := x+y-s-t
def second (x y s t : K) := x^2+y^2-s^2-t^2
def third (x y s t : K) := x^3+y^3-s^3-t^3
def invariant (a b c : K) := 4*a*c-a^4-3*b^2

theorem cubic_pair (x y : K) : 2*(x^3+y^3)=3*(x+y)*(x^2+y^2)-(x+y)^3 := by grind

/-- One displacement produces two translates of the same quadratic discriminant. -/
theorem discriminants (x y s t : K) :
    let a := first x y s t
    let b := second x y s t
    let c := third x y s t
    3*a^2*(s-t)^2 = 3*(a*(s+t+a)-b)^2 + invariant a b c ∧
    3*a^2*(x-y)^2 = 3*(a*(s+t)-b)^2 + invariant a b c := by
  simp only [first,second,third,invariant]
  constructor <;> grind

theorem secant_zero (x y : K) : invariant (x-y) (x^2-y^2) (x^3-y^3)=0 := by
  simp only [invariant]
  grind

/-- The second and fourth moments of a nonadjacent half-set force characteristic seven. -/
theorem fourth_obstruction (a κ : K) (second_moment : 2*κ=a^2)
    (fourth_moment : 6*κ^2=5*a^4) : 7*a^4=0 := by
  have h := congrArg (fun v : K => v^2) second_moment
  grind

end Erdos41.MomentPairCoordinates
#print axioms Erdos41.MomentPairCoordinates.cubic_pair
#print axioms Erdos41.MomentPairCoordinates.discriminants
#print axioms Erdos41.MomentPairCoordinates.secant_zero
#print axioms Erdos41.MomentPairCoordinates.fourth_obstruction
