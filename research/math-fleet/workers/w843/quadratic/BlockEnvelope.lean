import Mathlib

/-! Weighted even- and odd-order Bonferroni inequalities for a finite block. -/

namespace Fleet687.Bonferroni

open Finset

/-- The signed elementary symmetric sums up to the prescribed degree. -/
def blockTrunc {ι : Type*} (P : Finset ι) (v : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ T ∈ P.powerset, if T.card ≤ r then ∏ i ∈ T, -v i else 0

private theorem blockTrunc_zero {ι : Type*} (P : Finset ι) (v : ι → ℝ) :
    blockTrunc P v 0 = 1 := by
  classical
  simp [blockTrunc]

private theorem blockTrunc_insert {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (p : ι) (outside : p ∉ P) (v : ι → ℝ) (r : ℕ) :
    blockTrunc (insert p P) v (r+1) =
      blockTrunc P v (r+1) - v p * blockTrunc P v r := by
  unfold blockTrunc
  rw [sum_powerset_insert outside, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro T hT
  have fresh : p ∉ T := fun h => outside (mem_powerset.mp hT h)
  rw [card_insert_of_notMem fresh, prod_insert fresh]
  by_cases small : T.card ≤ r
  · rw [if_pos small, if_pos (Nat.succ_le_succ small)]
  · rw [if_neg small, if_neg (fun h => small (Nat.le_of_succ_le_succ h)), mul_zero]

/-- Evaluating the signed sieve at any weights in [0,1] brackets the product
survival density between its odd lower and even upper truncations. This applies
both to reciprocal prime densities and to the zero-one hit pattern at each site. -/
theorem block_trunc_envelopes {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (bounds : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1) (k : ℕ) :
    blockTrunc P v (2*k+1) ≤ (∏ i ∈ P, (1-v i)) ∧
    (∏ i ∈ P, (1-v i)) ≤ blockTrunc P v (2*k) := by
  classical
  induction P using Finset.induction_on generalizing k with
  | empty => simp [blockTrunc]
  | @insert p P outside ih =>
    have hp := bounds p (mem_insert_self _ _)
    have rest : ∀ i ∈ P, 0 ≤ v i ∧ v i ≤ 1 :=
      fun i hi => bounds i (mem_insert_of_mem hi)
    let density := ∏ i ∈ P, (1-v i)
    have nonneg : 0 ≤ density := prod_nonneg fun i hi => sub_nonneg.mpr (rest i hi).2
    rw [prod_insert outside, blockTrunc_insert P p outside v (2*k)]
    constructor
    · have lower := (ih rest k).1
      have upper := mul_le_mul_of_nonneg_left (ih rest k).2 hp.1
      linarith only [lower, upper]
    · cases k with
      | zero =>
        simp only [Nat.mul_zero, blockTrunc_zero]
        have upper : density ≤ 1 := by simpa only [Nat.mul_zero, blockTrunc_zero] using (ih rest 0).2
        have loss : 0 ≤ v p * density := mul_nonneg hp.1 nonneg
        change (1-v p)*density ≤ 1
        linarith
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by omega, blockTrunc_insert P p outside v (2*k+1)]
        have upper := (ih rest (k+1)).2
        rw [show 2*(k+1) = (2*k+1)+1 by omega] at upper
        have lower := mul_le_mul_of_nonneg_left (ih rest k).1 hp.1
        linarith only [upper, lower]

/-- The difference of successive even and odd truncations is exactly one
nonnegative elementary symmetric moment, with no rounding or coefficient loss. -/
theorem block_trunc_gap {ι : Type*} (P : Finset ι) (v : ι → ℝ) (k : ℕ) :
    blockTrunc P v (2*k) - blockTrunc P v (2*k+1) =
      ∑ T ∈ P.powersetCard (2*k+1), ∏ i ∈ T, v i := by
  classical
  unfold blockTrunc
  rw [← sum_sub_distrib, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro T _hT
  by_cases small : T.card ≤ 2*k
  · rw [if_pos small, if_pos (show T.card ≤ 2*k+1 by omega),
      if_neg (show T.card ≠ 2*k+1 by omega), sub_self]
  · rw [if_neg small]
    by_cases single : T.card = 2*k+1
    · rw [if_pos single.le, if_pos single, zero_sub]
      have sign : (-1 : ℝ)^(2*k+1) = -1 := by simp [pow_succ, pow_mul]
      have prod : (∏ i ∈ T, -v i) = (-1 : ℝ)^T.card * ∏ i ∈ T, v i := by
        simp_rw [← neg_one_mul (v _)]
        rw [prod_mul_distrib]
        simp
      rw [prod, single, sign, neg_one_mul, neg_neg]
    · rw [if_neg (show ¬T.card ≤ 2*k+1 by omega), if_neg single, sub_zero]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.block_trunc_envelopes
#print axioms Fleet687.Bonferroni.block_trunc_gap
