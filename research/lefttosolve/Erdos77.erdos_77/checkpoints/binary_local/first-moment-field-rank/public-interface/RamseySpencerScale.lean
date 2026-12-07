module
prelude
public import RamseySpencerFactorial
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- The factor 4 needed to replace k! by (k-2)! is included in the
squared factorial estimate. -/
theorem spencer_scale (t : Nat) (large : 123≤t) :
    3*(2*t+2)^(2*t+2)≤2^(3*t+1)*factorial (2*t) := by
  let r := 2*t
  let k := r+2
  let P := 2^(3*t+3)
  have hk : 248≤k := by dsimp [k,r]; omega
  have high := spencer_factorial_gap k hk
  have pow8 : 8^k=P^2 := by
    dsimp only [P]
    rw [show 8^k=2^(3*k) from (Nat.pow_mul 2 3 k).symm,←Nat.pow_mul]
    congr 1
    dsimp [k,r]; omega
  have lhs : (12*k^2*k^k)^2=144*k^4*(k^k)^2 := calc
    _ = (12^2*(k^2)^2)*(k^k)^2 := by rw [Nat.mul_pow,Nat.mul_pow]
    _ = _ := by rw [←Nat.pow_mul k 2 2]; rfl
  have squared : (12*k^2*k^k)^2≤(P*factorial k)^2 := by
    rw [lhs,Nat.mul_pow,←pow8]
    exact high
  have root : 12*k^2*k^k≤P*factorial k := by
    by_contra rev
    have bad := Nat.pow_lt_pow_left (show P*factorial k<12*k^2*k^k by omega) (by decide : 2≠0)
    omega
  have fk : factorial k=(k*(r+1))*factorial r := by
    change factorial (r+2)=((r+2)*(r+1))*factorial r
    rw [factorial,factorial]; ac_rfl
  have small : k*(r+1)≤k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left k (by dsimp [k]; omega)
  have mul : k^2*(12*k^k)≤k^2*(P*factorial r) := calc
    _ = 12*k^2*k^k := by ac_rfl
    _ ≤ P*factorial k := root
    _ = (k*(r+1))*(P*factorial r) := by rw [fk]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ small
  have gt : 0<k := by omega
  have reduced := Nat.le_of_mul_le_mul_left mul (Nat.pow_pos gt)
  have p4 : P=2^(3*t+1)*4 := by
    dsimp only [P]
    rw [show 3*t+3=(3*t+1)+2 by omega,Nat.pow_add]
  have final : 4*(3*k^k)≤4*(2^(3*t+1)*factorial r) := calc
    _ = 12*k^k := by rw [show 12=4*3 from rfl]; ac_rfl
    _ ≤ P*factorial r := reduced
    _ = _ := by rw [p4]; ac_rfl
  exact Nat.le_of_mul_le_mul_left final (by decide : 0<4)

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_scale
