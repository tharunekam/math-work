prelude
import RamseyPropertyBCensus

namespace Erdos77PropertyB

open Erdos77ExtensionRows (Mask size)

private theorem pow_two_positive (n : Nat) : 1≤(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- An r-uniform family that is monochromatic somewhere under every
binary vertex coloring needs strictly more than 2^(r-1) edges for
r≥2. The interval n=r+d is encoded without any truncated exponents. -/
theorem strict_uniform_count (r d : Nat) (F : List Mask)
    (uniform : ∀s∈F,size (r+1+d+1) s=r+2)
    (cover : ∀x,1≤hits (r+1+d+1) true F x+hits (r+1+d+1) false F x) :
    (2:Int)^(r+1)<(F.length:Int) := by
  have count:=propertyB_census (r+1+d) (r+2) (r+2) F F uniform uniform cover
  have rem : r+1+d+1-(r+2)=d := by omega
  have full : (2:Int)^(r+1+d+1) = 2*((2:Int)^(r+1)*2^d) := by
    rw [Int.pow_succ,Int.pow_add,Int.mul_comm _ 2]
  rw [full,rem] at count
  apply Int.lt_of_not_ge
  intro bound
  have P:=pow_two_positive d
  have A : 2≤(2:Int)^(r+1) := by rw [Int.pow_succ]; have h:=pow_two_positive r; omega
  have difference:=Int.mul_nonneg (show 0≤(2:Int)^(r+1)-(F.length:Int) by omega)
    (show 0≤(2:Int)^d-1 by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_one] at difference
  omega

end Erdos77PropertyB

#print axioms Erdos77PropertyB.strict_uniform_count
