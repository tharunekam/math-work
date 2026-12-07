module
prelude
public import FirstCellNumerator

@[expose] public section
namespace Erdos41.FirstCellTelescope
open FirstCellNumerator

/-- Positive and negative numerators of 30*v^5 F(u/v). Keeping the two
nonnegative components separate makes the endpoint cancellation exact. -/
def endpointPos (u v : Nat) := 30*u*v^4+5*u^3*v^2
def endpointNeg (u : Nat) := 3*u^5

/-- Exact one-cell telescoping lower bound after integral denominator
clearing. The lower envelope uses a truncated natural numerator; its
rounding direction only strengthens this inequality. -/
theorem one (a c u v y : Nat) (square : u^2+y=v^2) :
    let b := a+c
    a*b^5*endpointPos u v+a*endpointNeg (a*u) ≤
      a*b^5*endpointNeg u+a*endpointPos (a*u) (b*v)+
        c*u*numerator a b (u^2) y := by
  let b := a+c
  let pos := 30*a*b^4*v^4+5*alpha3 a b*u^2*v^2
  let neg := 3*alpha5 a b*u^4
  let n := numerator a b (u^2) y
  have raw : n=pos-neg := by
    dsimp only [n,numerator,pos,neg]
    rw [square]
    have vv : (v^2)^2=v^4 := by grind
    have uu : (u^2)^2=u^4 := by grind
    rw [vv,uu]
  have upper : pos≤n+neg := by rw [raw]; omega
  have scaled := Nat.mul_le_mul_left (c*u) upper
  rw [Nat.mul_add (c*u) n neg] at scaled
  have id :
      a*b^5*endpointPos u v+a*endpointNeg (a*u)+c*u*neg =
      a*b^5*endpointNeg u+a*endpointPos (a*u) (b*v)+c*u*pos := by
    dsimp only [b,pos,neg,alpha3,alpha5,endpointPos,endpointNeg]
    grind
  change a*b^5*endpointPos u v+a*endpointNeg (a*u)≤
    a*b^5*endpointNeg u+a*endpointPos (a*u) (b*v)+c*u*n
  omega

end Erdos41.FirstCellTelescope
#print axioms Erdos41.FirstCellTelescope.one
