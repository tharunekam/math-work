module
public import RamseySpencerChoose
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Positivity

public section

namespace Erdos77Spencer

/-- On dyadic target orders n=k*2^t, the standard real-valued Spencer
condition holds precisely up to the indicated index, for every k≥248. -/
theorem spencer_condition_iff (k t : ℕ) (large : 248≤k) :
    Real.exp 1*(2*((k.choose 2*((k*2^t).choose (k-2)) : ℕ):ℝ)+2) ≤ (2:ℝ)^(k.choose 2) ↔
      2*t+2≤k := by
  let E := k.choose 2
  let c := (k*2^t).choose (k-2)
  change Real.exp 1*(2*((E*c:ℕ):ℝ)+2)≤(2:ℝ)^E ↔ 2*t+2≤k
  have pos : (0:ℝ)≤2*((E*c:ℕ):ℝ)+2 := by positivity
  constructor
  · intro cert
    by_contra over
    have h := Erdos77RamseyEntropy.spencer_over_budget k t large (by omega)
    change 2^E≤4*c at h
    have ep : 1≤E := Nat.choose_pos (by omega)
    have cp : c≤E*c := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right c ep
    have low : 2^E < 2*(2*(E*c)+2) := by omega
    have real_low : (2:ℝ)^E < 2*(2*((E*c:ℕ):ℝ)+2) := by exact_mod_cast low
    exact (not_le_of_gt (real_low.trans_le (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le pos))) cert
  · intro scale
    have h := Erdos77RamseyEntropy.spencer_binomial_budget_all k t large scale
    change 6*(E*c+1)≤2^E at h
    have num : 3*(2*(E*c)+2)≤2^E := by omega
    have real_bound : (3:ℝ)*(2*((E*c:ℕ):ℝ)+2)≤(2:ℝ)^E := by exact_mod_cast num
    exact (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le pos).trans real_bound

end Erdos77Spencer

#print axioms Erdos77Spencer.spencer_condition_iff
