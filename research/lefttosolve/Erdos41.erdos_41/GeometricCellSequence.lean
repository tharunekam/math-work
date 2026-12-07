module
prelude
public import Init.Data.Int.OfNat
public import FirstCellTelescope
public import SignedCellSequence

@[expose] public section
namespace Erdos41.GeometricCellSequence
open FirstCellNumerator FirstCellTelescope SignedCellSequence

def u (a d : Nat) := a^d
def v (b d : Nat) := b^d
def pos (a b m d : Nat) :=
  a*b^(5*(m+1-d))*endpointPos (u a d) (v b d)
def neg (a b m d : Nat) :=
  a*b^(5*(m+1-d))*endpointNeg (u a d)
def charge (a b m d : Nat) :=
  let x := (u a d)^2
  let y := (v b d)^2-x
  (b-a)*b^(5*(m-d))*u a d*numerator a b x y

/-- All signed finite cell errors cancel to the two endpoints with a
single common natural denominator. -/
theorem telescoped (a b m : Nat) (ab : a≤b) :
    pos a b m 0+neg a b m (m+1) ≤
      pos a b m (m+1)+neg a b m 0+total (charge a b m) (m+1) := by
  apply accumulate
  intro d hd
  let U := u a d
  let V := v b d
  let x := U^2
  let y := V^2-x
  let c := b-a
  let n := numerator a b x y
  let w := b^(5*(m-d))
  have uv : U≤V := Nat.pow_le_pow_left ab d
  have sq : x+y=V^2 := by
    have bound := Nat.pow_le_pow_left uv 2
    dsimp only [x,y]
    omega
  have bc : a+c=b := by dsimp only [c]; omega
  have one := FirstCellTelescope.one a c U V y sq
  dsimp only at one
  rw [bc] at one
  change a*b^5*endpointPos U V+a*endpointNeg (a*U)≤
    a*b^5*endpointNeg U+a*endpointPos (a*U) (b*V)+c*U*n at one
  have scale := Nat.mul_le_mul_left w one
  have wn : b^(5*(m+1-d))=b^5*w := by
    rw [show 5*(m+1-d)=5+5*(m-d) by omega,Nat.pow_add]
  have next : b^(5*(m+1-(d+1)))=w := by
    change b^(5*(m+1-(d+1)))=b^(5*(m-d))
    rw [show m+1-(d+1)=m-d by omega]
  have ua : u a (d+1)=a*U := by dsimp only [u,U]; rw [Nat.pow_succ,Nat.mul_comm]
  have vb : v b (d+1)=b*V := by dsimp only [v,V]; rw [Nat.pow_succ,Nat.mul_comm]
  unfold pos neg
  rw [wn,next,ua,vb]
  change a*(b^5*w)*endpointPos U V+a*w*endpointNeg (a*U)≤
    a*w*endpointPos (a*U) (b*V)+a*(b^5*w)*endpointNeg U+(c*w*U*n)
  grind

end Erdos41.GeometricCellSequence
#print axioms Erdos41.GeometricCellSequence.telescoped
