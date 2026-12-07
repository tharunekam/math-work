module
public import RamseyClassicalMomentCriterion
public import RamseyAlterationUniversal

@[expose] public section

namespace Erdos77RamseyEntropy

private theorem falling_eq_native (n j : ℕ) : falling n j=n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [falling,Nat.descFactorial_succ,ih]

theorem binomialViaFalling_eq (n k : ℕ) : binomialViaFalling n k=n.choose k := by
  rw [binomialViaFalling,falling_eq_native,factorial_eq_nat,Nat.choose_eq_descFactorial_div_factorial]

/-- A uniform finite alteration budget. Exactly 2^t vertices may be
removed from the original (k+1)2^t-vertex sample. -/
theorem scaled_alteration_budget (t k : ℕ) (scale : 2*t+3≤k) :
    2*(((k+1)*2^t).choose k)≤2^t*2^(k.choose 2) := by
  simpa only [binomialViaFalling_eq] using altered_binomial_all_indices t k scale

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.scaled_alteration_budget

#print axioms Erdos77RamseyEntropy.binomialViaFalling_eq
