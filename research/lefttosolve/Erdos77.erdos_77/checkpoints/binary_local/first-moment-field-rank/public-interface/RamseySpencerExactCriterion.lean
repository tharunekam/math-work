module
public import RamseySpencerRealCriterion
public import RamseySpencerSmall
public import RamseyAlterationCriterion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos77Spencer

open Erdos77RamseyEntropy

private theorem load_eq (k t : ℕ) :
    spencerLoad k t=2*(k.choose 2*((k*2^t).choose (k-2))+1) := by
  simp only [spencerLoad, binomialViaFalling_eq]

private theorem load_mono (k : ℕ) {s t : ℕ} (hst : s≤t) :
    spencerLoad k s≤spencerLoad k t := by
  have h := Nat.choose_le_choose (k-2) (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0<2) hst))
  have h' := Nat.mul_le_mul_left (k.choose 2) h
  rw [load_eq,load_eq]
  omega

private theorem cast_load (k t : ℕ) : (spencerLoad k t:ℝ)=
    2*((k.choose 2*((k*2^t).choose (k-2)) : ℕ):ℝ)+2 := by
  rw [load_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

private theorem cast_capacity (k : ℕ) : (spencerCapacity k:ℝ)=(2:ℝ)^(k.choose 2) := by
  simp only [spencerCapacity,binomialViaFalling_eq,Nat.cast_pow,Nat.cast_ofNat]

/-- All dyadic orders and all k≥2, using the original real exponential
constant in Spencer's condition. The finite cutoff corrections are explicit. -/
theorem exact_spencer_criterion (k t : ℕ) (hk : 2≤k) :
    Real.exp 1*(2*((k.choose 2*((k*2^t).choose (k-2)) : ℕ):ℝ)+2) ≤ (2:ℝ)^(k.choose 2) ↔
      t<spencerFirstBad k := by
  by_cases large : 248≤k
  · rw [spencer_condition_iff k t large,spencer_first_bad_large k large]
    omega
  rw [←cast_load,←cast_capacity]
  have ok := spencer_small_certified k hk (by omega)
  have bounds : (spencerFirstBad k=0 ∨ 11*spencerLoad k (spencerFirstBad k-1)≤4*spencerCapacity k) ∧
      10*spencerCapacity k<27*spencerLoad k (spencerFirstBad k) := of_decide_eq_true ok
  have positive : (0:ℝ)≤(spencerLoad k t:ℝ) := by positivity
  have lower : (27:ℝ)/10≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have upper : Real.exp 1≤(11:ℝ)/4 := by linarith [Real.exp_one_lt_d9]
  constructor
  · intro good
    by_contra bad
    have h := Nat.mul_le_mul_left 27 (load_mono k (show spencerFirstBad k≤t by omega))
    have n := Nat.lt_of_lt_of_le bounds.2 h
    have a : (10:ℝ)*(spencerCapacity k:ℝ)<27*(spencerLoad k t:ℝ) := by exact_mod_cast n
    have c : (spencerCapacity k:ℝ)<(27/10:ℝ)*(spencerLoad k t:ℝ) := by linarith
    exact (not_le_of_gt (c.trans_le (mul_le_mul_of_nonneg_right lower positive))) good
  · intro good
    have h := Nat.mul_le_mul_left 11 (load_mono k (show t≤spencerFirstBad k-1 by omega))
    have last := bounds.1.resolve_left (show spencerFirstBad k≠0 by omega)
    have n := Nat.le_trans h last
    have a : (11:ℝ)*(spencerLoad k t:ℝ)≤4*(spencerCapacity k:ℝ) := by exact_mod_cast n
    have c : (11/4:ℝ)*(spencerLoad k t:ℝ)≤(spencerCapacity k:ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right upper positive).trans c

end Erdos77Spencer

#print axioms Erdos77Spencer.exact_spencer_criterion
