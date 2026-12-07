module
prelude
public import FirstOffsetComparison
public import GeometricOffsetPowers

@[expose] public section
namespace Erdos41.GeometricOffsetSignal
open MinimalGeometricShift GeometricRadialCoefficients FirstCellNumerator

def cellWeight (a b M d : Nat) :=
  let u := a^d
  let v := b^d
  b^(5*(M-d))*u*numerator a b (u^2) (v^2-u^2)

def geometricTerm (B G j D d : Nat) :=
  let A := B+1
  let s := shift B d
  let u := B^(2*d)
  let v := A^(2*d)
  let c := direction u v j D
  B^(6*s)*u*(c.1*u+c.2*v)*A^(G-(6*s+4*d))

private theorem align (C r k N P S U T V g W L0 : Nat)
    (raw : C*(r*N*T*V)^2≤(S*P*k*(L0*V^4))^2) :
    C*(r*(T*V^2*g)*(W*U*N))^2 ≤
      (k*(L0*(W*V^5))*(S*U*P*g))^2 := by
  let H := U*g*W*V
  have scale := Nat.mul_le_mul_left (H^2) raw
  calc
    _ = H^2*(C*(r*N*T*V)^2) := by dsimp only [H]; grind
    _ ≤ H^2*(S*P*k*(L0*V^4))^2 := scale
    _ = _ := by dsimp only [H]; grind

/-- A common-denominator cell estimate for the actual geometric grid
and its floor-rounded integer directions. -/
theorem lower (B M G j D E d : Nat) (bp : 0<B) (dm : d≤M)
    (room : 6*shift B d+4*d≤G) (dp : 2≤D)
    (retained : RefinedEllipticScalar.accuracy j*E^2 ≤
      (RefinedEllipticScalar.accuracy j-1)*(D-2)^2) :
    let A := B+1
    let a := B^2
    let b := A^2
    2*E^2*(B^6*A^G*cellWeight a b M d)^2 ≤
      (A^6*(30*b^5*b^(5*M))*geometricTerm B G j D d)^2 := by
  let A := B+1
  let a := B^2
  let b := A^2
  let s := shift B d
  let u := B^(2*d)
  let v := A^(2*d)
  let N := numerator a b (u^2) (v^2-u^2)
  let c := direction u v j D
  let P := c.1*u+c.2*v
  let W := b^(5*(M-d))
  let g := A^(G-(6*s+4*d))
  have ab : a≤b := Nat.pow_le_pow_left (Nat.le_succ B) 2
  have uv : u≤v := Nat.pow_le_pow_left (Nat.le_succ B) _
  have sq := Nat.pow_le_pow_left uv 2
  have cut : u^2+(v^2-u^2)=v^2 := by omega
  have den : denominator b (u^2) (v^2-u^2)=30*b^5*v^4 := by
    unfold denominator
    rw [cut,←Nat.pow_mul v 2 2]
  have raw := FirstOffsetComparison.weighted a b u v (B^(6*s)) (A^(6*s))
    (B^6) (A^6) j D E ab uv (Nat.pow_pos bp) (Nat.pow_pos (Nat.succ_pos B)) dp
    retained (GeometricOffsetPowers.shift_lower B d bp)
  dsimp only at raw
  change 2*E^2*(B^6*N*A^(6*s)*v)^2≤(B^(6*s)*P*A^6*denominator b (u^2) (v^2-u^2))^2 at raw
  rw [den] at raw
  have comparison := align (2*E^2) (B^6) (A^6) N P (B^(6*s)) u (A^(6*s)) v
    g W (30*b^5) raw
  have scale : A^(6*s)*v^2*g=A^G := by
    dsimp only [v,g]
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    congr 1
    dsimp only [s] at *
    omega
  have ua : a^d=u := by dsimp only [a,u]; rw [←Nat.pow_mul]
  have vb : b^d=v := by dsimp only [b,v]; rw [←Nat.pow_mul]
  have mean : W*v^5=b^(5*M) := by
    rw [←vb]
    dsimp only [W]
    rw [←Nat.pow_mul b d 5,←Nat.pow_add b]
    congr 1
    omega
  have target : cellWeight a b M d=W*u*N := by unfold cellWeight; rw [ua,vb]
  rw [scale,mean,←target] at comparison
  exact comparison

end Erdos41.GeometricOffsetSignal
#print axioms Erdos41.GeometricOffsetSignal.lower
