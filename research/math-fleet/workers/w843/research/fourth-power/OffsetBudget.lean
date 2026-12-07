import OffsetMoments
import SixthOrders

namespace Fleet687.Bonferroni

open Finset Nat

def offsetOrder (c m j : ℕ) : ℕ := if j<m then sixthOrder .high j else 2^c+1

private theorem offset_members_prime {x c m j p : ℕ} (hp : p ∈ offsetPrimes x c m j) : p.Prime := by
  dsimp only [offsetPrimes] at hp
  split at hp <;> exact (mem_primesLE.mp (mem_filter.mp hp).1).2

private theorem full_even_positive (P : Finset ℕ) (k : ℕ) (prime : ∀ p ∈ P,p.Prime) :
    0 < blockTrunc P (fun p : ℕ => (p:ℝ)⁻¹) (2*k) := by
  have positive : 0 < ∏ p ∈ P,(1-(p:ℝ)⁻¹) := by
    apply prod_pos
    intro p hp
    have big : (1:ℝ) < p := by exact_mod_cast (prime p hp).one_lt
    have small := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) big
    exact sub_pos.mpr (by simpa only [one_div,inv_one] using small)
  exact positive.trans_le (block_trunc_envelopes P _ (fun p _ => reciprocal_unit_interval p) k).2

private theorem bottom_rank_gap (x c m : ℕ) :
    let P := offsetPrimes x c m m
    let v := fun p : ℕ => (p:ℝ)⁻¹
    blockTrunc P v (2*offsetOrder c m m) - blockTrunc P v (2*offsetOrder c m m+1) = 0 := by
  let P := offsetPrimes x c m m
  have subset : P ⊆ range (2^c+1) := by
    intro p hp
    have here := hp
    simp only [P,offsetPrimes,if_neg (Nat.lt_irrefl _),mem_filter] at here
    exact mem_range.mpr (by have small := here.2.2; omega)
  have size := card_le_card subset
  rw [card_range] at size
  have beyond : P.card < 2*offsetOrder c m m+1 := by
    simp only [offsetOrder,if_neg (Nat.lt_irrefl _)]
    omega
  change blockTrunc P _ _ - blockTrunc P _ _ = _
  rw [block_trunc_gap,powersetCard_eq_empty.mpr beyond,sum_empty]

theorem offset_sieve_moments (x c m : ℕ) (base : 162≤c) (large : 14≤m)
    (outside : (∑ p ∈ offsetPrimes x c m 0,(p:ℝ)⁻¹) ≤ 51/100) :
    let Q := offsetPrimes x c m
    let v := fun p:ℕ => (p:ℝ)⁻¹
    (∀ j<m+1,0<blockTrunc (Q j) v (2*offsetOrder c m j)) ∧
    (∑ j ∈ range (m+1),
      (blockTrunc (Q j) v (2*offsetOrder c m j)-blockTrunc (Q j) v (2*offsetOrder c m j+1))/
        blockTrunc (Q j) v (2*offsetOrder c m j) ≤ 511/512) := by
  let Q := offsetPrimes x c m
  let v := fun p:ℕ => (p:ℝ)⁻¹
  refine ⟨fun j _ => full_even_positive _ _ (fun _ hp => offset_members_prime hp),?_⟩
  rw [sum_range_succ,bottom_rank_gap,zero_div,add_zero]
  apply (sum_le_sum ?_).trans (offset_complete_budget m (by omega))
  intro j hj
  have early := mem_range.mp hj
  by_cases zero : j=0
  · subst j
    have h := (trunc_one_two_exact (Q 0) v).1
    have empty : blockTrunc (Q 0) v 0=1 := by simp [blockTrunc]
    have rank : 2*offsetOrder c m 0=0 := by
      simp [offsetOrder,show 0<m by omega,sixthOrder]
    rw [rank]
    change (blockTrunc (Q 0) v 0-blockTrunc (Q 0) v 1)/blockTrunc (Q 0) v 0 ≤ 51/100
    calc _ = ∑ p ∈ Q 0,v p := by rw [empty,h]; ring
         _ ≤ _ := outside
  by_cases low : j≤3
  · have small := (offset_large_moments x c m j large (by omega) base).1.2
    simpa only [offsetAllowance,offsetOrder,if_pos early,sixthOrder,initialTwos,if_neg zero,
      if_pos low,Nat.mul_one,Q,v] using small
  by_cases mid : j<10
  · have small := (offset_large_moments x c m j large mid base).2.2
    simpa only [offsetAllowance,offsetOrder,if_pos early,sixthOrder,initialTwos,if_neg zero,
      if_neg low,if_pos mid,Q,v] using small
  · let k := 2+(j-1)/2
    have order : offsetOrder c m j=k := by
      simp only [offsetOrder,if_pos early,sixthOrder,initialTwos,if_neg zero,if_neg low,if_neg mid,k]
    have loss := (offset_rank_loss (Q j) k (offset_block_masses x c m j early base)).2
    rw [order]
    simp only [offsetAllowance,if_neg zero,if_neg low,if_neg mid]
    refine loss.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    dsimp only [k]
    omega

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offset_sieve_moments
