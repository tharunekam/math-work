import OffsetMass
import OffsetPartition

namespace Fleet687.Bonferroni

open Finset Nat

theorem offset_block_subset (x c m j : ℕ) (early : j<m) :
    offsetPrimes x c m j ⊆
      (Ioc (offsetEnd c m (j+1)) ((offsetEnd c m (j+1))^2)).filter Nat.Prime := by
  have point : offsetEnd c m j=(offsetEnd c m (j+1))^2 := by
    unfold offsetEnd
    rw [show m-j=(m-(j+1))+1 by omega,pow_succ (2:ℕ) (m-(j+1)),←pow_mul]
    congr 1
    ring
  intro p hp
  rcases mem_filter.mp (show p∈(primesLE x).filter
      (fun p => offsetEnd c m (j+1)<p ∧ p≤offsetEnd c m j) by
    simpa only [offsetPrimes,if_pos early] using hp) with ⟨member,lo,hi⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,point ▸ hi⟩,(mem_primesLE.mp member).2⟩

theorem offset_block_masses (x c m j : ℕ) (early : j<m) (base : 162≤c) :
    (∑ p ∈ offsetPrimes x c m j,(p:ℝ)⁻¹) ≤ 4/5 := by
  let a := c*2^(m-(j+1))
  have high : 162≤a := by
    exact base.trans ((Nat.mul_one c) ▸ Nat.mul_le_mul_left c (show 1≤2^(m-(j+1)) by positivity))
  have bound := offset_square_mass a high
  exact (sum_le_sum_of_subset_of_nonneg (offset_block_subset x c m j early) (fun p _ _ => by positivity)).trans bound

theorem offset_large_moments (x c m j : ℕ) (large : 14≤m) (front : j<10) (base : 162≤c) :
    let P := offsetPrimes x c m j
    let v := fun p:ℕ => (p:ℝ)⁻¹
    (13/25 ≤ blockTrunc P v 2 ∧
      (blockTrunc P v 2-blockTrunc P v 3)/blockTrunc P v 2 ≤ ((193:ℝ)/250)^3*(25/78)) ∧
    (1/3 ≤ blockTrunc P v 4 ∧
      (blockTrunc P v 4-blockTrunc P v 5)/blockTrunc P v 4 ≤ ((193:ℝ)/250)^5/40) := by
  let a := c*2^(m-(j+1))
  have sixteen : 16≤(2:ℕ)^(m-(j+1)) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤m-(j+1))
  have high : 2048≤a := (by decide : 2048≤162*16).trans (Nat.mul_le_mul base sixteen)
  have subset := offset_block_subset x c m j (by omega)
  have tol : (∑ p ∈ offsetPrimes x c m j,(p:ℝ)⁻¹) ≤ 193/250 :=
    (sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => by positivity)).trans (fifth_square_mass _ high)
  apply fifth_low_moments_of _ tol
  intro p hp
  have lo := (mem_Ioc.mp (mem_filter.mp (subset hp)).1).1
  have endpoint : 100 ≤ offsetEnd c m (j+1) :=
    (by decide : 100 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤a))
  have prime_large : (100:ℝ) ≤ p := by exact_mod_cast endpoint.trans lo.le
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) prime_large

def offsetAllowance (j : ℕ) : ℝ :=
  if j=0 then 51/100 else if j≤3 then ((193:ℝ)/250)^3*(25/78)
  else if j<10 then ((193:ℝ)/250)^5/40 else 10*((2:ℝ)/5)^(j+3)

theorem offset_complete_budget (m : ℕ) (hm : 10≤m) :
    (∑ j ∈ range m,offsetAllowance j) ≤ 511/512 := by
  let r : ℝ := 2/5
  have geom (k : ℕ) : (∑ i ∈ range k,r^i)+(5/3)*r^k=5/3 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      dsimp only [r] at ih ⊢
      linarith only [ih]
  have tail (n : ℕ) : (∑ j ∈ range n,offsetAllowance (10+j)) ≤ 10*r^13*(5/3) := by
    have factor (j : ℕ) : offsetAllowance (10+j)=10*r^13*r^j := by
      simp only [offsetAllowance,if_neg (show 10+j≠0 by omega),if_neg (show ¬10+j≤3 by omega),
        if_neg (show ¬10+j<10 by omega),show 10+j+3=13+j by omega,pow_add]
      dsimp only [r]
      ring
    have bound : (∑ j ∈ range n,r^j) ≤ 5/3 := by
      have nonnegative : 0≤5/3*r^n := by dsimp only [r]; positivity
      linarith only [geom n,nonnegative]
    calc _ = ∑ j ∈ range n,10*r^13*r^j := sum_congr rfl fun j _ => factor j
         _ = 10*r^13*(∑ j ∈ range n,r^j) := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left bound (by dsimp only [r]; positivity)
  have front : (∑ j ∈ range 10,offsetAllowance j)+10*r^13*(5/3) ≤ 511/512 := by
    norm_num [sum_range_succ,offsetAllowance,r]
  have split : (∑ j ∈ range m,offsetAllowance j) =
      (∑ j ∈ range 10,offsetAllowance j)+(∑ j ∈ range (m-10),offsetAllowance (10+j)) := by
    conv_lhs => rw [show m=10+(m-10) by omega,sum_range_add]
  rw [split]
  exact (add_le_add (le_refl _) (tail (m-10))).trans front

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offset_block_subset
#print axioms Fleet687.Bonferroni.offset_block_masses
#print axioms Fleet687.Bonferroni.offset_large_moments
#print axioms Fleet687.Bonferroni.offset_complete_budget
