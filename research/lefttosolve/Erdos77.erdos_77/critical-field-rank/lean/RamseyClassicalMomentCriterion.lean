module
public import RamseyFactorialCubic
public import RamseyBinomialWitness
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Erdos77RamseyEntropy

theorem factorial_eq_nat (k : ℕ) : factorial k=k.factorial := by
  induction k with
  | zero => rfl
  | succ k h => rw [factorial, Nat.factorial_succ, h]

theorem classical_moment_witness (t k : ℕ) (scale : 2*t+4≤k) :
    2*(k*2^t).choose k<2^(k.choose 2) := by
  apply binomial_witness t k k.factorial _ _ scale
  · rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  · rw [← factorial_eq_nat]
    exact absolute_factorial_gap k (by omega)
  · cases k with
    | zero => decide
    | succ j =>
      simpa only [Nat.choose_one_right, Nat.add_sub_cancel] using
        (Nat.add_one_mul_choose_eq j 1).symm

/-- The uniform cutoff cannot be reduced to 2t+3 for this exact binomial test. -/
theorem three_offset_fails : 2^((7 : ℕ).choose 2)≤2*((7*2^2 : ℕ).choose 7) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.factorial_eq_nat
#print axioms Erdos77RamseyEntropy.classical_moment_witness

#print axioms Erdos77RamseyEntropy.three_offset_fails
