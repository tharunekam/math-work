import BandMoments

/-! Combine the separate moment estimates for all bands in the sieve. -/

namespace Fleet687.Bonferroni

open Finset Nat

private theorem variable_prime {x c m j p : ℕ} (hp : p∈bandSet x c m j) : p.Prime := by
  dsimp only [bandSet,bandPrimes] at hp
  split at hp <;> exact (mem_primesLE.mp (mem_filter.mp hp).1).2

private theorem variable_positive (P : Finset ℕ) (k : ℕ) (prime : ∀ p∈P,p.Prime) :
    0<blockTrunc P (fun p:ℕ => (p:ℝ)⁻¹) (2*k) := by
  have positive : 0<∏ p∈P,(1-(p:ℝ)⁻¹) := by
    apply prod_pos
    intro p hp
    have big : (1:ℝ)<p := by exact_mod_cast (prime p hp).one_lt
    have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) big
    exact sub_pos.mpr (by simpa only [one_div,inv_one] using h)
  exact positive.trans_le (block_trunc_envelopes P _ (fun p _ => reciprocal_unit_interval p) k).2

theorem band_moments (x c m : ℕ) (base : 1024≤c) (depth : 14 ≤ m) :
    let Q := bandSet x c m
    let k := bandOrder c m
    let v := fun p:ℕ => (p:ℝ)⁻¹
    (∀ j<10+m+1,0<blockTrunc (Q j) v (2*k j)) ∧
    (∑ j∈range (10+m+1),
      (blockTrunc (Q j) v (2*k j)-blockTrunc (Q j) v (2*k j+1))/
        blockTrunc (Q j) v (2*k j) ≤ 511/512) := by
  let Q := bandSet x c m
  let k := bandOrder c m
  let v := fun p:ℕ => (p:ℝ)⁻¹
  let ratio := fun j:ℕ => (blockTrunc (Q j) v (2*k j)-blockTrunc (Q j) v (2*k j+1))/
    blockTrunc (Q j) v (2*k j)
  refine ⟨fun j _ => variable_positive _ _ (fun _ h => variable_prime h),?_⟩
  change (∑ j∈range (10+m+1),ratio j)≤511/512
  have bottom : ratio (10+m)=0 := by
    have last : bandEnd c m (10+m)=2^(64*c) := by rw [band_end_tail]; simp
    have subset : Q (10+m)⊆range (2^(64*c)+1) := by
      intro p hp
      change p∈bandPrimes x (bandEnd c m) (10+m) (10+m) at hp
      rw [bandPrimes,if_neg (Nat.lt_irrefl _)] at hp
      have h := (mem_filter.mp hp).2.2
      rw [last] at h
      exact mem_range.mpr (by omega)
    have size := card_le_card subset
    rw [card_range] at size
    have beyond : (Q (10+m)).card < 2*k (10+m)+1 := by
      simp only [k,bandOrder,if_neg (by omega : ¬10+m<10),if_neg (Nat.lt_irrefl _)]
      omega
    dsimp only [ratio]
    rw [block_trunc_gap,powersetCard_eq_empty.mpr beyond,sum_empty,zero_div]
  have top : (∑ j∈range 10,ratio j)≤∑ j∈range 10,topLoss j := by
    apply sum_le_sum
    intro j hj
    have early := mem_range.mp hj
    have wrapped := top_moment_loss (Q j) j early (band_top_mass x c m j base depth early)
      (fun p hp => band_top_small x c m j p base early hp)
    simpa only [ratio,k,bandOrder,if_pos early] using wrapped
  have tail : (∑ j∈range m,ratio (10+j))≤∑ j∈range m,smallLoss j := by
    apply sum_le_sum
    intro j hj
    have early := mem_range.mp hj
    have ord : k (10+j)=4+j/2 := by
      simp only [k,bandOrder,if_neg (by omega : ¬10+j<10),if_pos (by omega : 10+j<10+m),
        show 10+j-10=j by omega]
    simpa only [ratio,ord] using dyadic_tail_loss (Q (10+j)) j (band_tail_mass x c m j early base)
  rw [sum_range_succ,bottom,add_zero,sum_range_add]
  exact (add_le_add top tail).trans (variable_total_budget m)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.band_moments
