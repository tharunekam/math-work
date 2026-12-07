module
prelude
public import RamseySpencerFactorial
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- Remove the two extra factorial factors in the explicit k! estimate
without taking square roots, so the same proof covers both parities. -/
theorem spencer_reduced_square (r : Nat) (large : 248≤r+2) :
    9*((r+2)^(r+2))^2≤2^(3*(r+2)-4)*(factorial r)^2 := by
  let k := r+2
  let f := factorial r
  have gap := spencer_factorial_gap k large
  have hk : 2≤k := by dsimp [k]; omega
  have kpos : 0<k := by dsimp [k]; omega
  have fk : factorial k=(k*(r+1))*f := by
    change factorial (r+2)=((r+2)*(r+1))*factorial r
    rw [factorial,factorial]
    ac_rfl
  have small : k*(r+1)≤k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left k (by dsimp [k]; omega)
  have upper : factorial k≤k^2*f := by rw [fk]; exact Nat.mul_le_mul_right _ small
  have pow4 : (k^2)^2=k^4 := by rw [←Nat.pow_mul]
  have mul : k^4*(144*(k^k)^2)≤k^4*(8^k*f^2) := calc
    _ = 144*k^4*(k^k)^2 := by ac_rfl
    _ ≤ 8^k*(factorial k)^2 := gap
    _ ≤ 8^k*(k^2*f)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
    _ = _ := by rw [Nat.mul_pow,pow4]; ac_rfl
  have reduced := Nat.le_of_mul_le_mul_left mul (Nat.pow_pos kpos)
  have decomp : 8^k=16*2^(3*k-4) := calc
    _ = 2^(3*k) := (Nat.pow_mul 2 3 k).symm
    _ = 2^(4+(3*k-4)) := congrArg (fun z : Nat => 2^z) (by omega)
    _ = _ := Nat.pow_add _ _ _
  have hl : 16*(9*(k^k)^2)≤16*(2^(3*k-4)*f^2) := calc
    _ = 144*(k^k)^2 := by rw [show 144=16*9 from rfl]; ac_rfl
    _ ≤ 8^k*f^2 := reduced
    _ = _ := by rw [decomp]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hl (by decide : 0<16)

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_reduced_square
