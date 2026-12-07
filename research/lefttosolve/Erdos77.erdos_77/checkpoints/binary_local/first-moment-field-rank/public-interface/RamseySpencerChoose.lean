module
public import RamseySpencerBudget
public import RamseyClassicalMomentCriterion

public section

namespace Erdos77RamseyEntropy

/-- Spencer's integer sufficient condition at n=(2t+2)2^t, valid from
the first even k=248 at which the rational replacement exp(1)<3 suffices. -/
theorem spencer_binomial_budget (t : ℕ) (large : 123≤t) :
    6*((2*t+2).choose 2 * (((2*t+2)*2^t).choose (2*t))+1)≤2^((2*t+2).choose 2) := by
  apply spencer_integer_budget t _ _ large
  · simpa only [Nat.choose_one_right,Nat.add_sub_cancel,Nat.mul_comm] using
      (Nat.add_one_mul_choose_eq (2*t+1) 1).symm
  · apply Nat.choose_pos
    have h := Nat.mul_le_mul_left (2*t+2) (show 1≤2^t from Nat.pow_pos (by decide : 0<2))
    rw [Nat.mul_one] at h
    omega
  · rw [factorial_eq_nat,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_binomial_budget
