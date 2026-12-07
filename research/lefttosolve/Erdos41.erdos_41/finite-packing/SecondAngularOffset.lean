module
prelude
public import SecondAngularKernel
public import GeometricOffsetSignal
public import GeometricCeilingOffset

@[expose] public section
namespace Erdos41.SecondAngularOffset
open GeometricOffsetSignal MinimalGeometricShift GeometricRadialCoefficients

def weight (a b M d : Nat) :=
  b^(9*(M-d))*a^d*SecondAngularKernel.numerator (a^d) (b^d)

private theorem align (C r k N P S t v g u w : Nat)
    (raw : C*(r*N*t*v)^2≤(S*P*k*(8*v^8))^2) :
    C*(r*(t*v^2*g)*(w*u*N))^2 ≤ (k*(8*(w*v^9))*(S*u*P*g))^2 := by
  let H := g*u*w*v
  calc
    _ = H^2*(C*(r*N*t*v)^2) := by dsimp only [H]; grind
    _ ≤ H^2*(S*P*k*(8*v^8))^2 := Nat.mul_le_mul_left _ raw
    _ = _ := by dsimp only [H]; grind

theorem lower (B M G j D E d : Nat) (bp : 0<B) (dm : d≤M)
    (room : 6*shift B d+4*d≤G) (dp : 2≤D)
    (retained : RefinedEllipticScalar.accuracy j*E^2≤(RefinedEllipticScalar.accuracy j-1)*(D-2)^2) :
    let A := B+1
    let a := B^2
    let b := A^2
    2*E^2*(B^6*A^G*weight a b M d)^2≤(A^6*(8*b^(9*M))*geometricTerm B G j D d)^2 := by
  let A := B+1
  let a := B^2
  let b := A^2
  let s := shift B d
  let u := B^(2*d)
  let v := A^(2*d)
  let c := direction u v j D
  let P := c.1*u+c.2*v
  let W := b^(9*(M-d))
  let g := A^(G-(6*s+4*d))
  let N := SecondAngularKernel.numerator u v
  have raw := SecondAngularKernel.weighted u v (B^(6*s)) (A^(6*s)) (B^6) (A^6) j D E
    (Nat.pow_le_pow_left (Nat.le_succ B) _) (Nat.pow_pos bp) (Nat.pow_pos (Nat.succ_pos B))
    dp retained (GeometricOffsetPowers.shift_lower B d bp)
  change 2*E^2*(B^6*N*A^(6*s)*v)^2≤(B^(6*s)*P*A^6*(8*v^8))^2 at raw
  have comparison := align (2*E^2) (B^6) (A^6) N P (B^(6*s)) (A^(6*s)) v g u W raw
  have scale : A^(6*s)*v^2*g=A^G := by
    dsimp only [v,g]; rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    congr 1; dsimp only [s] at *; omega
  have ua : a^d=u := by dsimp only [a,u]; rw [←Nat.pow_mul]
  have vb : b^d=v := by dsimp only [b,v]; rw [←Nat.pow_mul]
  have den : W*v^9=b^(9*M) := by
    rw [←vb]; dsimp only [W]; rw [←Nat.pow_mul b d 9,←Nat.pow_add]
    congr 1; omega
  have target : weight a b M d=W*u*N := by unfold weight; rw [ua,vb]
  rw [scale,den,←target] at comparison
  exact comparison

end Erdos41.SecondAngularOffset
#print axioms Erdos41.SecondAngularOffset.lower
