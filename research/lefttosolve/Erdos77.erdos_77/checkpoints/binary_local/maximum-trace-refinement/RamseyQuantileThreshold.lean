prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Quantiles

def good (c k : Nat) : Prop :=
  (c*(k*k))*20^(2*k) < 2^((k-2)/2)*17^(2*k)

private theorem coefficient (k : Nat) (large : 724≤k) :
    20^4*((k+2)*(k+2)) ≤ (2*17^4)*(k*k) := by
  have floor : 100*k≤k*k := Nat.mul_le_mul_right k (by omega)
  have sq : (k+2)*(k+2)=k*k+4*k+4 := by
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm k 2]
    omega
  rw [sq]
  change 160000*(k*k+4*k+4)≤167042*(k*k)
  omega

private theorem two_step (c k : Nat) (large : 724≤k) (prev : good c k) : good c (k+2) := by
  have exp : 2*(k+2)=2*k+4 := by omega
  have half : ((k+2)-2)/2=(k-2)/2+1 := by omega
  unfold good at *
  rw [exp,half,Nat.pow_add 20,Nat.pow_add 17,Nat.pow_succ 2 ((k-2)/2)]
  calc
    _ = (c*20^(2*k))*(20^4*((k+2)*(k+2))) := by ac_rfl
    _ ≤ (c*20^(2*k))*((2*17^4)*(k*k)) :=
      Nat.mul_le_mul_left _ (coefficient k large)
    _ = ((c*(k*k))*20^(2*k))*(2*17^4) := by ac_rfl
    _ < (2^((k-2)/2)*17^(2*k))*(2*17^4) :=
      Nat.mul_lt_mul_of_pos_right prev (by decide)
    _ = _ := by ac_rfl

theorem propagate (c k0 : Nat) (threshold : 724≤k0)
    (even : good c k0) (odd : good c (k0+1)) (k : Nat) (large : k0≤k) : good c k := by
  have all : ∀ i : Nat, good c (k0+i) ∧ good c ((k0+1)+i) := by
    intro i
    induction i with
    | zero => exact ⟨even,odd⟩
    | succ i ih =>
      rw [show k0+(i+1)=(k0+1)+i by omega,show (k0+1)+(i+1)=(k0+i)+2 by omega]
      exact ⟨ih.2,two_step c (k0+i) (by omega) ih.1⟩
  have h := (all (k-k0)).1
  rw [show k0+(k-k0)=k by omega] at h
  exact h

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 12000 in
theorem half_threshold (k : Nat) (large : 798≤k) : good 16 k :=
  propagate 16 798 (by decide) (by unfold good; decide) (by unfold good; decide) k large

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 12000 in
theorem quarter_threshold (k : Nat) (large : 870≤k) : good 64 k :=
  propagate 64 870 (by decide) (by unfold good; decide) (by unfold good; decide) k large

/-- If the p/q retention bound applies to A, the scaled first-moment
certificate makes A strictly less than one J-th of the critical order. -/
theorem cardinal_fraction (k n L a J : Nat) (positive : 0<n)
    (firstMoment : 2^((k-2)/2)≤n) (quadratic : L*L≤4*n)
    (sparse : 17^k*a≤20^k*(k*L))
    (certificate : good (4*(J*J)) k) : J*a<n := by
  unfold good at certificate
  have e := Nat.lt_of_lt_of_le certificate (Nat.mul_le_mul_right _ firstMoment)
  have amplified := Nat.mul_lt_mul_of_pos_left e positive
  have exponent : 2*k=k+k := by omega
  have low : (J*(20^k*(k*L)))*(J*(20^k*(k*L)))≤n*((4*(J*J))*(k*k)*20^(2*k)) := by
    calc
      _ = ((J*J)*(20^k*20^k)*(k*k))*(L*L) := by ac_rfl
      _ ≤ ((J*J)*(20^k*20^k)*(k*k))*(4*n) := Nat.mul_le_mul_left _ quadratic
      _ = _ := by rw [exponent,Nat.pow_add]; ac_rfl
  have high : n*(n*17^(2*k))=(17^k*n)*(17^k*n) := by
    rw [exponent,Nat.pow_add]
    ac_rfl
  have strict := Nat.lt_of_le_of_lt low amplified
  rw [high] at strict
  have small : J*(20^k*(k*L))<17^k*n :=
    Nat.lt_of_not_ge (fun opposed => (Nat.not_le_of_gt strict) (Nat.mul_le_mul opposed opposed))
  have both := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left J sparse) small
  rw [show J*(17^k*a)=17^k*(J*a) by ac_rfl] at both
  exact Nat.lt_of_not_ge (fun opposed => (Nat.not_le_of_gt both) (Nat.mul_le_mul_left _ opposed))

end Erdos77Quantiles

#print axioms Erdos77Quantiles.cardinal_fraction
#print axioms Erdos77Quantiles.propagate
#print axioms Erdos77Quantiles.half_threshold
#print axioms Erdos77Quantiles.quarter_threshold
