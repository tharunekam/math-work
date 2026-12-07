module
prelude
public import RamseyAlterationBudget
public import RamseyAlterationFinite
public import Init.Omega
public import Init.Data.Nat.Dvd
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

private theorem falling_le_power (n k : Nat) : falling n k≤n^k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k h =>
    rw [falling,Nat.pow_succ,Nat.mul_comm (n^k) n]
    exact Nat.mul_le_mul (Nat.sub_le n k) h

private theorem full_count (n k : Nat) : factorial k*binomialViaFalling n k≤n^k := by
  rw [binomialViaFalling,Nat.mul_comm]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (falling_le_power _ _)

private theorem pair_count (k : Nat) : binomialViaFalling k 2*2=k*(k-1) := by
  have divides : 2 ∣ k*(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases even : k%2=0
    · rw [Nat.mul_mod,even,Nat.zero_mul]
    · have odd : (k-1)%2=0 := by omega
      rw [Nat.mul_mod,odd,Nat.mul_zero]
  have eq : binomialViaFalling k 2=k*(k-1)/2 := by
    simp only [binomialViaFalling,falling,factorial,Nat.mul_one,Nat.sub_zero]
    rw [Nat.mul_comm (k-1) k]
  rw [eq,Nat.div_mul_cancel divides]

/-- The actual integer binomial coefficients, expressed as a falling
factorial divided by a factorial, obey the finite alteration budget
for all indices. Large and small cases use the same coefficient. -/
theorem altered_binomial_all_indices (t k : Nat) (scale : 2*t+3≤k) :
    2*binomialViaFalling ((k+1)*2^t) k≤2^t*2^(binomialViaFalling k 2) := by
  by_cases hk : k<13
  · exact alteration_small t k hk scale
  have pos (n : Nat) : 0<factorial n := by
    induction n with
    | zero => decide
    | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  exact alteration_budget t k _ _ _ scale (pos k) (full_count _ k)
    (alteration_factorial_gap k (by omega)) (pair_count k)

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.altered_binomial_all_indices
