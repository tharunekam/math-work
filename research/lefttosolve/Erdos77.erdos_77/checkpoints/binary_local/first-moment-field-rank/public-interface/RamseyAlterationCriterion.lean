module
public import RamseyClassicalMomentCriterion
public import RamseyAlterationBudget
public import RamseyAlterationFinite

@[expose] public section

namespace Erdos77RamseyEntropy

private theorem falling_eq_native (n j : ℕ) : falling n j=n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [falling,Nat.descFactorial_succ,ih]

private theorem binomialViaFalling_eq (n k : ℕ) : binomialViaFalling n k=n.choose k := by
  rw [binomialViaFalling,falling_eq_native,factorial_eq_nat,Nat.choose_eq_descFactorial_div_factorial]

/-- A uniform finite alteration budget. Exactly 2^t vertices may be
removed from the original (k+1)2^t-vertex sample. -/
theorem scaled_alteration_budget (t k : ℕ) (scale : 2*t+3≤k) :
    2*(((k+1)*2^t).choose k)≤2^t*2^(k.choose 2) := by
  by_cases hk : k<13
  · simpa only [binomialViaFalling_eq] using alteration_small t k hk scale
  apply alteration_budget t k k.factorial _ _ scale (Nat.factorial_pos k)
  · rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  · rw [←factorial_eq_nat]
    exact alteration_factorial_gap k (by omega)
  · cases k with
    | zero => decide
    | succ j =>
      simpa only [Nat.choose_one_right,Nat.add_sub_cancel] using
        (Nat.add_one_mul_choose_eq j 1).symm

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.scaled_alteration_budget
