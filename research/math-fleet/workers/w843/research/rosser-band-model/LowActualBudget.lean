import LowActualMass
import LowGeometric
import BandDomination

namespace Fleet687.Rosser.HornerBound

open Finset Fleet687.Bonferroni

private theorem weight_unit (p : ℕ) : 0≤primeWeight p ∧ primeWeight p≤1 :=
  ⟨(primeWeight_bounds p).1,(primeWeight_bounds p).2.le⟩

private theorem trunc_pos (Q : Finset ℕ) (k : ℕ) : 0<blockTrunc Q primeWeight (2*k) :=
  (Finset.prod_pos (fun p (_ : p∈Q) => sub_pos.mpr (primeWeight_bounds p).2)).trans_le
    (block_trunc_envelopes Q primeWeight (fun p _ => weight_unit p) k).2

private theorem shell_ratio (Q : Finset ℕ) (j : ℕ) (k : ℕ) (order : k=2+j/2)
    (mass : ∑ p∈Q,primeWeight p≤4/5) :
    (blockTrunc Q primeWeight (2*k)-blockTrunc Q primeWeight (2*k+1))/
      blockTrunc Q primeWeight (2*k) ≤ lowLoss (j/2) := by
  have union := union_bound primeWeight weight_unit Q.toList
  rw [weightSum_eq_prime_sum _ _ (Finset.nodup_toList Q),
    remaining_as_product _ _ (Finset.nodup_toList Q),Finset.toList_toFinset] at union
  have envelope := (block_trunc_envelopes Q primeWeight (fun p _ => weight_unit p) k).2
  have denom : (1/5:ℝ)≤blockTrunc Q primeWeight (2*k) := by linarith only [mass,union,envelope]
  let r := 2*k+1
  have term := distinct_rank_bound Q (Q.powersetCard r) primeWeight r
    (fun p => (weight_unit p).1) (by intro T ht; exact ht) mass
  have rank : r=5+2*(j/2) := by dsimp [r]; omega
  rw [block_trunc_gap, div_le_iff₀ (trunc_pos Q k)]
  change (∑ T∈Q.powersetCard r,∏ p∈T, primeWeight p) ≤ lowLoss (j/2)*blockTrunc Q primeWeight (2*k)
  refine term.trans ?_
  have smaller := mul_le_mul_of_nonneg_left denom
    (show 0≤lowLoss (j/2) by unfold lowLoss; positivity)
  rw [rank]
  calc _ = lowLoss (j/2)*(1/5) := by unfold lowLoss; ring
       _ ≤ _ := smaller

theorem physical_low_budget (x c m : ℕ) (base : 1024≤c) :
    -familySum (state x c m).extra primeWeight ≤ familySum (state x c m).core primeWeight/32 := by
  let Q := block x c m
  let k := halfOrder c m
  let U := fun j => blockTrunc (Q j) primeWeight (2*k j)
  let L := fun j => blockTrunc (Q j) primeWeight (2*k j+1)
  let loss := fun j => (U j-L j)/U j
  have main := low_shell_total m loss (by
    intro j hj
    exact shell_ratio (Q j) j (k j) (by simp [k,halfOrder,hj]) (low_shell_mass x c m j base hj))
  have bottom : loss m=0 := by
    have small : Q m ⊆ Finset.range (2^(384*c)+1) := by
      intro p hp
      change p∈bandPrimes (lowLimit x c m) (edge c m) m m at hp
      rw [bandPrimes,if_neg (Nat.lt_irrefl m)] at hp
      have h := (Finset.mem_filter.mp hp).2.2
      rw [edge_last] at h
      exact Finset.mem_range.mpr (by omega)
    have size := Finset.card_le_card small
    rw [Finset.card_range] at size
    have big : (Q m).card < 2*k m+1 := by
      simp only [k,halfOrder,if_neg (Nat.lt_irrefl m)]
      omega
    dsimp only [loss,U,L]
    rw [block_trunc_gap,Finset.powersetCard_eq_empty.mpr big,Finset.sum_empty,zero_div]
  have total : (∑ j∈Finset.range (m+1),loss j)≤1/32 := by
    rw [Finset.sum_range_succ,bottom,add_zero]
    exact main
  have disjoint := physical_blocks_disjoint (by omega : 0<c) x m
  have actual := accumulated_relative 2 Q k primeWeight (m+1) disjoint (fun j _ => trunc_pos (Q j) (k j))
  let C := familySum (state x c m).core primeWeight
  let E := familySum (state x c m).extra primeWeight
  change C+E=C*(1-∑ j∈Finset.range (m+1),loss j) at actual
  have unit := (physical_low_sandwich (by omega : 0<c) x m primeWeight weight_unit).2
  have positive : 0≤C := (Finset.prod_nonneg (fun p (_ : p∈(state x c m).carrier) =>
    sub_nonneg.mpr (weight_unit p).2)).trans unit
  change -E≤C/32
  linarith only [actual,mul_le_mul_of_nonneg_left total positive]

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.physical_low_budget
