module
prelude
public import GeometricRadialCoefficients
public import GeometricShiftSignal
public import FirstCellNumerator

@[expose] public section
namespace Erdos41.SecondAngularKernel
open GeometricRadialCoefficients

def numerator (u v : Nat) :=
  let m := u^2*(v^2-u^2)
  let n := v^4
  8*n^2+4*m*n+3*m^2

private theorem kernel (m c : Nat) :
    c*(8*(m+c)^2+4*m*(m+c)+3*m^2)^2≤64*(m+c)^5 := by
  have extra : c*(8*(m+c)^2+4*m*(m+c)+3*m^2)^2+
    (40*c^2*m^3+95*c*m^4+64*m^5)=64*(m+c)^5 := by grind
  omega

theorem weighted (u v s t r k j D E : Nat) (uv : u≤v)
    (up : 0<u) (vp : 0<v) (dp : 2≤D)
    (retained : RefinedEllipticScalar.accuracy j*E^2≤(RefinedEllipticScalar.accuracy j-1)*(D-2)^2)
    (shift : r^2*t^2*v^6≤k^2*s^2*(v^6+u^6)) :
    let c := direction u v j D
    2*E^2*(r*numerator u v*t*v)^2 ≤
      (s*(c.1*u+c.2*v)*k*(8*v^8))^2 := by
  let x := u^2
  let y := v^2-x
  let m := x*y
  let C := x^2+x*y+y^2
  let N := numerator u v
  let L := 8*v^8
  let c := direction u v j D
  let P := c.1*u+c.2*v
  have xyp : x+y=v^2 := by have sq := Nat.pow_le_pow_left uv 2; dsimp only [x,y]; omega
  have xp : 0<x^2 := Nat.pow_pos (Nat.pow_pos up)
  have cp : 0<C := by dsimp only [C]; omega
  have fact : (u^2+v^2)*C=v^6+u^6 := calc
    _ = C*(x+(x+y)) := by rw [xyp]; exact Nat.mul_comm _ _
    _ = x^3+(x+y)^3 := FirstCellNumerator.factor x y
    _ = _ := by rw [xyp]; dsimp only [x]; grind
  have mc : m+C=v^4 := calc
    _ = (x+y)^2 := by dsimp only [m,C]; grind
    _ = _ := by rw [xyp]; grind
  have sch : C*N^2≤v^4*L^2 := by
    have bound := kernel m C
    rw [mc] at bound
    change C*(8*(v^4)^2+4*m*v^4+3*m^2)^2≤v^4*(8*v^8)^2
    calc
      _ ≤ 64*(v^4)^5 := bound
      _ = _ := by grind
  have cell : C*(u*N)^2≤u^2*v^2*(v*L)^2 := calc
    _ = u^2*(C*N^2) := by grind
    _ ≤ u^2*(v^4*L^2) := Nat.mul_le_mul_left _ sch
    _ = _ := by grind
  have radial := (angle u v j D E uv vp dp retained).2
  change 2*E^2*(u^2+v^2)≤P^2 at radial
  have raw := GeometricShiftSignal.lower u v s t C r k (u*N) (v*L) P E
    cp fact radial shift cell
  have wp : 0<(u*v)^2 := Nat.pow_pos (Nat.mul_pos up vp)
  change 2*E^2*(r*N*t*v)^2≤(s*P*k*L)^2
  apply Nat.le_of_mul_le_mul_left _ wp
  calc
    _ = 2*E^2*(r*(u*N)*t*v^2)^2 := by grind
    _ ≤ (s*u*P*k*(v*L))^2 := raw
    _ = _ := by grind

end Erdos41.SecondAngularKernel
#print axioms Erdos41.SecondAngularKernel.weighted
