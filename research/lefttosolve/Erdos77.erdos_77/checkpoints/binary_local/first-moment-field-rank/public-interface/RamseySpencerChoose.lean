module
public import RamseySpencerBudget
public import RamseyClassicalMomentCriterion
public import RamseyAlterationBoundary

public section

namespace Erdos77RamseyEntropy

private theorem twice_edges (r : ℕ) : 2*((r+2).choose 2)=(r+2)*(r+1) := by
  simpa only [Nat.choose_one_right,Nat.add_sub_cancel,Nat.mul_comm] using
    (Nat.add_one_mul_choose_eq (r+1) 1).symm

/-- The local lemma meets the dyadic target for all indices 2t+2≤k,
uniformly once k≥248. -/
theorem spencer_binomial_budget_all (k t : ℕ) (large : 248≤k) (scale : 2*t+2≤k) :
    6*(k.choose 2 * ((k*2^t).choose (k-2))+1) ≤ 2^(k.choose 2) := by
  let r := k-2
  have ek : k=r+2 := by dsimp only [r]; omega
  have edges := twice_edges r
  rw [←ek] at edges
  apply spencer_all_integer_budget r t (k.choose 2) ((k*2^t).choose (k-2)) (by omega)
    (by dsimp [r]; omega) (by simpa only [←ek] using edges)
  · apply Nat.choose_pos
    have h := Nat.mul_le_mul_left k (show 1≤2^t from Nat.pow_pos (by decide : 0<2))
    rw [Nat.mul_one] at h
    omega
  · rw [←ek,factorial_eq_nat,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _

/-- Above the index cutoff even the smaller right-hand comparison with
4 times the number of (k-2)-sets rules out Spencer's condition. -/
theorem spencer_over_budget (k t : ℕ) (large : 248≤k) (over : k≤2*t+1) :
    2^(k.choose 2) ≤ 4*((k*2^t).choose (k-2)) := by
  let r := k-2
  have ek : k=r+2 := by dsimp only [r]; omega
  have he := twice_edges r
  rw [←ek] at he
  have slope : k.choose 2≤(t+1)*r+1 := by
    have h := Nat.mul_le_mul_right r (show r+1≤2*t by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 t r] at h
    have expan : k*(r+1)=r*r+3*r+2 := by rw [ek]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]; omega
    rw [expan] at he
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have term := eightfold_binomial_lower r t (by omega)
  have growth := Nat.choose_le_choose r (Nat.mul_le_mul_right (2^t) (show r+1≤k by omega))
  calc
    _ ≤ 2^((t+1)*r+1) := Nat.pow_le_pow_right (by decide : 0<2) slope
    _ = 2*(2*2^t)^r := by
      rw [Nat.pow_succ 2 ((t+1)*r),Nat.pow_mul,Nat.pow_succ 2 t,Nat.mul_comm (2^t) 2,Nat.mul_comm _ 2]
    _ ≤ 2*(2*(((r+1)*2^t).choose r)) := Nat.mul_le_mul_left _ term
    _ ≤ 2*(2*((k*2^t).choose r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth)
    _ = _ := by rw [←Nat.mul_assoc]

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_binomial_budget_all
#print axioms Erdos77RamseyEntropy.spencer_over_budget
