module
prelude
public import Init
public import Init.Grind.Ring.Field
@[expose] public section

namespace Erdos41.MomentFreimanCircle
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

/-- The orthogonal template on four points preserves the first three moments. -/
theorem three_moments (a b : K) (h : a^2+b^2=1) :
    (a+(-a)+b+(-b)=0) ∧
    (a^2+(-a)^2+b^2+(-b)^2=2) ∧
    (a^3+(-a)^3+b^3+(-b)^3=0) := by
  constructor
  · grind
  constructor <;> grind

theorem fourth_error (a b : K) (h : a^2+b^2=1) : 1-a^4-b^4=2*a^2*b^2 := by
  have hr := congrArg (fun x : K => x^2) h
  grind

theorem determinant_square (a b c d : K) :
    (a*d-b*c)^2=(a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by grind

/-- Equality of unit-vector inner products forces the two directions to coincide. -/
theorem fixed_direction (a b c d : K) (h₁ : a^2+b^2=1)
    (h₂ : c^2+d^2=1) (dot : a*c+b*d=1) : c=a ∧ d=b := by
  have hz : (a*d-b*c)^2=0 := by rw [determinant_square,h₁,h₂,dot]; grind
  have hdet : a*d-b*c=0 := by
    apply Classical.byContradiction
    intro hn
    have hi : (a*d-b*c)*(a*d-b*c)⁻¹=1 := Field.mul_inv_cancel hn
    have hc := congrArg (fun x : K => x*((a*d-b*c)⁻¹)^2) hz
    grind
  constructor <;> grind

end Erdos41.MomentFreimanCircle
#print axioms Erdos41.MomentFreimanCircle.three_moments
#print axioms Erdos41.MomentFreimanCircle.fourth_error
#print axioms Erdos41.MomentFreimanCircle.fixed_direction
