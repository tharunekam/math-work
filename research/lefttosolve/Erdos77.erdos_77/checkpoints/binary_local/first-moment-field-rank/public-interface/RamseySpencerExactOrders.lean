module
public import RamseySpencerValues
public import RamseyExpFifty
public import RamseyAlterationCriterion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos77SpencerValues

open Erdos77RamseyEntropy

private theorem scaled_exp_bounds :
    ((numerator-1:ℕ):ℝ)≤(denominator:ℝ)*Real.exp 1 ∧
      (denominator:ℝ)*Real.exp 1≤((numerator+1:ℕ):ℝ) := by
  have p := abs_sub_le_iff.mp exp_one_near_fifty
  norm_num [numerator,denominator] at p ⊢
  constructor <;> linarith [p.1,p.2]

private theorem monotone_load {k m n : ℕ} (order : m≤n) : load k m≤load k n := by
  have mono := Nat.mul_le_mul_left (k.choose 2) (Nat.choose_le_choose (k-2) order)
  simp only [load,binomialViaFalling_eq]
  omega

/-- The measured neighboring inequalities determine feasibility for every
candidate order, not only the two inspected integer endpoints. -/
theorem exact_order_of_neighbors {k N : ℕ} (cert : verifiedNeighbors k N=true) (n : ℕ) :
    Real.exp 1*(load k n:ℝ)≤(capacity k:ℝ) ↔ n≤N := by
  have q : (numerator+1)*load k N≤denominator*capacity k ∧
      denominator*capacity k<(numerator-1)*load k (N+1) := of_decide_eq_true cert
  have pos : (0:ℝ)<denominator := by norm_num [denominator]
  have lo : (((numerator+1)*load k N:ℕ):ℝ)≤((denominator*capacity k:ℕ):ℝ) := by exact_mod_cast q.1
  have hi : ((denominator*capacity k:ℕ):ℝ)<(((numerator-1)*load k (N+1):ℕ):ℝ) := by exact_mod_cast q.2
  simp only [Nat.cast_mul] at lo hi
  have lower := mul_le_mul_of_nonneg_right scaled_exp_bounds.1 (Nat.cast_nonneg (load k (N+1)))
  have upper := mul_le_mul_of_nonneg_right scaled_exp_bounds.2 (Nat.cast_nonneg (load k N))
  have bad : (capacity k:ℝ)<Real.exp 1*(load k (N+1):ℝ) := by
    apply (mul_lt_mul_iff_right₀ pos).mp
    rw [←mul_assoc]
    exact hi.trans_le lower
  have good : Real.exp 1*(load k N:ℝ)≤(capacity k:ℝ) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [←mul_assoc]
    exact upper.trans lo
  constructor
  · intro h
    by_contra high
    have mono : (load k (N+1):ℝ)≤(load k n:ℝ) := by exact_mod_cast (monotone_load (k:=k) (show N+1≤n by omega))
    exact (not_le_of_gt (bad.trans_le (mul_le_mul_of_nonneg_left mono (Real.exp_pos 1).le))) h
  · intro h
    have mono : (load k n:ℝ)≤(load k N:ℝ) := by exact_mod_cast (monotone_load (k:=k) h)
    exact (mul_le_mul_of_nonneg_left mono (Real.exp_pos 1).le).trans good

/-- Seven exact optima for Spencer's 1977 condition with its original e. -/
theorem seven_unrestricted_optima (i : Fin 7) (n : ℕ) :
    let k := (sample i.val).1
    let N := (sample i.val).2
    Real.exp 1*(2*((k.choose 2*(n.choose (k-2)) : ℕ):ℝ)+2)≤(2:ℝ)^(k.choose 2) ↔ n≤N := by
  dsimp only
  have h := exact_order_of_neighbors (verified_seven_pairs i) n
  simp only [load,capacity,binomialViaFalling_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one] at h
  convert h using 2 <;> ring

end Erdos77SpencerValues

#print axioms Erdos77SpencerValues.exact_order_of_neighbors
#print axioms Erdos77SpencerValues.seven_unrestricted_optima
