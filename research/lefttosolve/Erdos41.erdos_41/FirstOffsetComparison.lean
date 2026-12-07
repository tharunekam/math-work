module
prelude
public import GeometricRadialCoefficients
public import GeometricShiftSignal
public import FirstCellNumerator

@[expose] public section
namespace Erdos41.FirstOffsetComparison
open FirstCellNumerator GeometricRadialCoefficients RefinedEllipticScalar

/-- Integral comparison for a whole geometric offset, with its actual
floored coefficients, its actual finite cell, and the physical-shift
weight supplied in rational coordinates s/t relative to r/k. -/
theorem weighted (a b u v s t r k j D E : Nat) (ab : a≤b) (uv : u≤v)
    (up : 0<u) (vp : 0<v) (dp : 2≤D)
    (retained : accuracy j*E^2≤(accuracy j-1)*(D-2)^2)
    (shift : r^2*t^2*v^6≤k^2*s^2*(v^6+u^6)) :
    let y := v^2-u^2
    let c := direction u v j D
    let P := c.1*u+c.2*v
    2*E^2*(r*numerator a b (u^2) y*t*v)^2 ≤
      (s*P*k*denominator b (u^2) y)^2 := by
  let U := u^2
  let y := v^2-U
  let N := numerator a b U y
  let L := denominator b U y
  let c := direction u v j D
  let P := c.1*u+c.2*v
  let C := U^2+U*y+y^2
  have u2pos : 0<U := Nat.pow_pos up
  have pos2 : 0<U^2 := Nat.pow_pos u2pos
  have cp : 0<C := by dsimp only [C]; omega
  have sq := Nat.pow_le_pow_left uv 2
  have ysum : U+y=v^2 := by dsimp only [U,y]; omega
  have fact : (u^2+v^2)*C=v^6+u^6 := calc
    (u^2+v^2)*C = C*(U+(U+y)) := by rw [ysum]; exact Nat.mul_comm _ _
    _ = U^3+(U+y)^3 := factor U y
    _ = v^6+u^6 := by rw [ysum]; dsimp only [U]; grind
  have sch := certified a b U y ab
  change C*N^2≤(U+y)^2*L^2 at sch
  rw [ysum] at sch
  have cell : C*(u*N)^2≤u^2*v^2*(v*L)^2 := calc
    _ = u^2*(C*N^2) := by grind
    _ ≤ u^2*((v^2)^2*L^2) := Nat.mul_le_mul_left _ sch
    _ = _ := by grind
  have radial := (angle u v j D E uv vp dp retained).2
  change 2*E^2*(u^2+v^2)≤P^2 at radial
  have raw := GeometricShiftSignal.lower u v s t C r k (u*N) (v*L) P E
    cp fact radial shift cell
  have wp : 0<(u*v)^2 := Nat.pow_pos (Nat.mul_pos up vp)
  change 2*E^2*(r*N*t*v)^2≤(s*P*k*L)^2
  apply Nat.le_of_mul_le_mul_left _ wp
  calc
    (u*v)^2*(2*E^2*(r*N*t*v)^2) = 2*E^2*(r*(u*N)*t*v^2)^2 := by grind
    _ ≤ (s*u*P*k*(v*L))^2 := raw
    _ = (u*v)^2*(s*P*k*L)^2 := by grind

end Erdos41.FirstOffsetComparison
#print axioms Erdos41.FirstOffsetComparison.weighted
