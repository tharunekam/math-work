module
prelude
public import Init
public import Init.Grind

@[expose] public section
namespace Erdos41.EndpointBufferedSurplus

theorem small (d H : Nat) (pos : 0<d) (size : d≤512)
    (diameter : 6*d^3+3*d^2+15*d≤24*H+6) : 2501*d^3<10000*H := by
  have bound := Nat.mul_le_mul_right (d^2) size
  have cube : d*d^2=d^3 := by grind only
  rw [cube] at bound
  omega

theorem tail (d H u : Nat) (pos : 0<d) (cap : 10000*H≤2501*d^3)
    (localBound : 16*u^3≤H) : 200*u<51*d := by
  apply Classical.byContradiction
  intro bad
  have le : 51*d≤200*u := by omega
  have cube := Nat.pow_le_pow_left le 3
  rw [Nat.mul_pow,Nat.mul_pow] at cube
  change 132651*d^3≤8000000*u^3 at cube
  have p : 0<d^3 := Nat.pow_pos pos
  omega

theorem central (d T lo hi : Nat) (large : 512≤d) (split : d+1=lo+hi+T)
    (left : 200*lo≤51*d+200) (right : 200*hi≤51*d+200) :
    2*d<5*(T-20) := by omega

theorem large (d H T extra : Nat) (pos : 0<d)
    (room : 6*d^3+3*d^2+15*d+24*extra≤24*H+6)
    (centralMass : 2*d<5*(T-20)) (surplus : (T-20)^3≤600*extra) :
    2501*d^3<10000*H := by
  have cube := Nat.pow_le_pow_left (Nat.le_of_lt centralMass) 3
  rw [Nat.mul_pow,Nat.mul_pow] at cube
  change 8*d^3≤125*(T-20)^3 at cube
  have p : 0<d^3 := Nat.pow_pos pos
  omega

end Erdos41.EndpointBufferedSurplus
#print axioms Erdos41.EndpointBufferedSurplus.small
#print axioms Erdos41.EndpointBufferedSurplus.tail
#print axioms Erdos41.EndpointBufferedSurplus.central
#print axioms Erdos41.EndpointBufferedSurplus.large
