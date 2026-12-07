module
prelude
public import PreviousGeometricShift

@[expose] public section
namespace Erdos41.GeometricOffsetPowers
open MinimalGeometricShift

private theorem power_two (x n : Nat) : (x^(6*n))^2=x^(12*n) := by
  rw [←Nat.pow_mul]
  congr 1
  omega

private theorem power_six (x n : Nat) : (x^(2*n))^6=x^(12*n) := by
  rw [←Nat.pow_mul]
  congr 1
  omega

/-- The physical comparison at the actual least offset, in the exact
coordinates used in the angular estimate. -/
theorem shift_lower (B d : Nat) (bp : 0<B) :
    let A := B+1
    let s := shift B d
    (B^6)^2*(A^(6*s))^2*(A^(2*d))^6 ≤
      (A^6)^2*(B^(6*s))^2*((A^(2*d))^6+(B^(2*d))^6) := by
  let A := B+1
  let s := shift B d
  change (B^6)^2*(A^(6*s))^2*(A^(2*d))^6 ≤
    (A^6)^2*(B^(6*s))^2*((A^(2*d))^6+(B^(2*d))^6)
  rw [power_two,power_two,power_six,power_six]
  have constB : (B^6)^2=B^12 := by rw [←Nat.pow_mul]
  have constA : (A^6)^2=A^12 := by rw [←Nat.pow_mul]
  rw [constB,constA,Nat.mul_assoc,←Nat.pow_add,←Nat.mul_add]
  exact PreviousGeometricShift.lower B d bp

/-- The exponential endpoint is at most the reciprocal of 4^k at
every offset at least k complete blocks long. -/
theorem tail (B k d : Nat) (long : k*(B+1)≤d) :
    4^k*(B^2)^d≤((B+1)^2)^d := by
  let A := B+1
  let r := d-k*A
  have split : k*A+r=d := by dsimp only [r,A]; omega
  have double : 2*B^A≤A^A := by
    apply Nat.le_trans _ (bernoulli B B)
    change 2*B^(B+1)≤B^(B+1)+(B+1)*B^B
    rw [Nat.pow_succ]
    grind
  have whole := Nat.pow_le_pow_left double (2*k)
  have akey (x : Nat) : (x^A)^(2*k)=(x^2)^(k*A) := by
    rw [←Nat.pow_mul,←Nat.pow_mul]
    congr 1
    grind
  rw [Nat.mul_pow,akey,akey] at whole
  have four : 2^(2*k)=4^k := by rw [Nat.pow_mul]
  rw [four] at whole
  have rest : (B^2)^r≤(A^2)^r :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ B) 2) r
  rw [←split,Nat.pow_add,Nat.pow_add]
  calc
    _ = (4^k*(B^2)^(k*A))*(B^2)^r := by grind
    _ ≤ ((B+1)^2)^(k*A)*((B+1)^2)^r := Nat.mul_le_mul whole rest

end Erdos41.GeometricOffsetPowers
#print axioms Erdos41.GeometricOffsetPowers.shift_lower
#print axioms Erdos41.GeometricOffsetPowers.tail
