module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.RmsFirstCell

/-- Both sides have denominator 30*B^5*Z^2 when the variables of the
finite-cell and pointwise tests are alpha=A/B and u=X/Z. -/
def left (A B X Z : Nat) : Nat :=
  30*A*B^4*Z^2 + 5*(A*B^4+A^2*B^3+A^3*B^2)*X*Z + 15*B^5*X^2

def right (A B X Z : Nat) : Nat :=
  30*B^5*Z^2 + 15*B^5*X*Z + 3*(A*B^4+A^2*B^3+A^3*B^2+A^4*B+A^5)*X^2

def remainder (a b x y : Nat) : Nat :=
  b^5*(30*y^2+75*x*y+30*x^2) +
  a*b^4*(120*y^2+310*x*y+118*x^2) +
  a^2*b^3*(180*y^2+485*x*y+170*x^2) +
  a^3*b^2*(120*y^2+340*x*y+100*x^2) +
  a^4*b*(30*y^2+90*x*y+15*x^2)

set_option maxHeartbeats 1000000

theorem cell (A B X Z : Nat) (ab : A≤B) (xz : X≤Z) : left A B X Z≤right A B X Z := by
  let b := B-A
  let y := Z-X
  have eB : B=A+b := by dsimp only [b]; omega
  have eZ : Z=X+y := by dsimp only [y]; omega
  have id : left A (A+b) X (X+y)+remainder A b X y=right A (A+b) X (X+y) := by
    unfold left right remainder
    grind
  rw [eB,eZ]
  omega

/-- Clearing denominators in (1-z)*(1+z/2)^2 <= 1. -/
theorem kernel (m k : Nat) : k*(2*(m+k)+m)^2≤4*(m+k)^3 := by
  have id : k*(2*(m+k)+m)^2+3*(m+k)*m^2+m^3=4*(m+k)^3 := by grind
  omega

end Erdos41.RmsFirstCell
#print axioms Erdos41.RmsFirstCell.cell
#print axioms Erdos41.RmsFirstCell.kernel
