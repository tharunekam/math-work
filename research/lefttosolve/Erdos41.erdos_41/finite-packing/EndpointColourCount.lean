module
prelude
public import Init
public import Init.Grind

@[expose] public section
namespace Erdos41.EndpointColourCount

/-- Counts forward in an arbitrary ordering by endpoint distance.
The third counter is twice the number of reserved positions. The fourth
accumulates the squared left/right imbalance after each insertion. -/
inductive Counts : Int → Int → Int → Int → Prop
  | empty : Counts 0 0 0 0
  | left {l r B E} (previous : Counts l r B E) :
      Counts (l+1) r
        (B+2+(l+r)*(l+r-1)+l*(l-1)+r*(r-1)+2*l)
        (E+(l+1-r)^2)
  | right {l r B E} (previous : Counts l r B E) :
      Counts l (r+1)
        (B+2+(l+r)*(l+r-1)+l*(l-1)+r*(r-1)+2*r)
        (E+(l-r-1)^2)

theorem invariant {l r B E : Int} (steps : Counts l r B E) :
    12*B=6*(l+r)^3-15*(l+r)^2+27*(l+r)+6*E := by
  induction steps <;> grind only

theorem finite_diameter {l r B E d H : Int} (steps : Counts l r B E)
    (rank : l+r=d+1) (room : B≤2*(H+1)) :
    6*d^3+3*d^2+15*d-6+6*E≤24*H := by
  have h := invariant steps
  rw [rank] at h
  have eq : 12*B=6*d^3+3*d^2+15*d+18+6*E := by grind only
  omega

theorem nonnegative {l r B E : Int} (steps : Counts l r B E) : 0≤E := by
  induction steps with
  | empty => decide
  | @left l r B E steps ih =>
    have sq : 0≤(l+1-r)^2 := by have h := Int.sq_nonneg (l+1-r); grind only
    omega
  | @right l r B E steps ih =>
    have sq : 0≤(l-r-1)^2 := by have h := Int.sq_nonneg (l-r-1); grind only
    omega

theorem strict {l r B E d H : Int} (steps : Counts l r B E)
    (rank : l+r=d+1) (positive : 0<d) (room : B≤2*(H+1)) :
    d^3<4*H := by
  have cap := finite_diameter steps rank room
  have energy := nonnegative steps
  have square : 0≤d^2 := by have h := Int.sq_nonneg d; grind only
  omega

end Erdos41.EndpointColourCount
#print axioms Erdos41.EndpointColourCount.invariant
#print axioms Erdos41.EndpointColourCount.finite_diameter
#print axioms Erdos41.EndpointColourCount.strict
