import BandModel

/-! Bound top-band and dyadic-tail moment losses in the variable-band sieve. -/

namespace Fleet687.Bonferroni

open Finset Nat

noncomputable def topMass : ℕ → ℝ
  | 0 => (1807:ℝ)/2500
  | 1 => (7383:ℝ)/10000
  | 2 => (6173:ℝ)/10000
  | 3 => (2623:ℝ)/5000
  | 4 => (1203:ℝ)/1250
  | 5 => (8351:ℝ)/10000
  | 6 => (1817:ℝ)/2500
  | 7 => (6567:ℝ)/10000
  | 8 => (656:ℝ)/625
  | 9 => (87:ℝ)/100
  | _ => 0

noncomputable def topDen (j : ℕ) : ℝ :=
  let s := topMass j
  if j=0 then 1 else if j≤3 then 1-s+s^2/2-s/2000 else if j≤7 then 1/3 else 3/10

noncomputable def topLoss (j : ℕ) : ℝ :=
  let n := 2*topHalfOrder j+1
  (topMass j)^n/((n.factorial:ℝ)*topDen j)

noncomputable def smallLoss (j : ℕ) : ℝ := 5*((4:ℝ)/5)^(j+8)/((9:ℕ).factorial:ℝ)

theorem band_top_mass (x c m j : ℕ) (base : 1024≤c) (depth : 14 ≤ m) (early : j<10) :
    (∑ p ∈ bandSet x c m j,(p:ℝ)⁻¹) ≤ topMass j := by
  let b := c*2^m
  have big : 1048576≤b := (by decide : 1048576≤1024*2^14).trans
    (Nat.mul_le_mul base (Nat.pow_le_pow_right (by decide) depth))
  apply (sum_le_sum_of_subset_of_nonneg (band_top_subset x c m j early)
    (fun p _ _ => by positivity)).trans
  change (∑ p ∈ (Ioc (2^(topEdge (j+1)*b)) (2^(topEdge j*b))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ _
  interval_cases j
  · simpa only [topEdge,topMass,Nat.mul_comm b 65536,Nat.mul_comm b 34200] using
      unequal_mass_0 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 34200,Nat.mul_comm b 17600] using
      unequal_mass_1 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 17600,Nat.mul_comm b 10100] using
      unequal_mass_2 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 10100,Nat.mul_comm b 6300] using
      unequal_mass_3 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 6300,Nat.mul_comm b 2650] using
      unequal_mass_4 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 2650,Nat.mul_comm b 1250] using
      unequal_mass_5 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 1250,Nat.mul_comm b 650] using
      unequal_mass_6 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 650,Nat.mul_comm b 360] using
      unequal_mass_7 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 360,Nat.mul_comm b 140] using
      unequal_mass_8 b (by omega)
  · simpa only [topEdge,topMass,Nat.mul_comm b 140,Nat.mul_comm b 64] using
      unequal_mass_9 b (by omega)

theorem top_moment_loss (P : Finset ℕ) (j : ℕ) (early : j<10)
    (mass : (∑ p ∈ P,(p:ℝ)⁻¹)≤topMass j) (small : ∀ p∈P,(p:ℝ)⁻¹≤1/1000) :
    let k := topHalfOrder j
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (blockTrunc P v (2*k)-blockTrunc P v (2*k+1))/blockTrunc P v (2*k) ≤ topLoss j := by
  have pos : 0<topDen j := by interval_cases j <;> norm_num [topDen,topMass]
  apply variable_rank_loss P (topHalfOrder j) mass pos
  by_cases zero : j=0
  · subst j
    norm_num [topDen,topHalfOrder,blockTrunc]
  by_cases second : j≤3
  · have rank : 2*topHalfOrder j=2 := by interval_cases j <;> simp_all [topHalfOrder]
    have s1 : topMass j≤1 := by interval_cases j <;> norm_num [topMass]
    simpa only [topDen,if_neg zero,if_pos second,rank] using variable_second P mass s1 small
  · apply le_trans ?_ (variable_even P (topHalfOrder j) mass small)
    interval_cases j <;> norm_num [topDen,topMass] at *

theorem band_top_small (x c m j p : ℕ) (base : 1024≤c) (early : j<10)
    (member : p∈bandSet x c m j) : (p:ℝ)⁻¹≤1/1000 := by
  have lo := (mem_Ioc.mp (mem_filter.mp (band_top_subset x c m j early member)).1).1
  have good : ∀ i : Fin 10, 64≤topEdge (i.val+1) := by decide
  have height := Nat.mul_le_mul (good ⟨j,early⟩)
    (Nat.mul_le_mul base (show 1≤(2:ℕ)^m by positivity))
  have ten : 10≤topEdge (j+1)*(c*2^m) := by omega
  have big := (by decide : 1000≤(2:ℕ)^10).trans (Nat.pow_le_pow_right (by decide) ten)
  have ir : (1000:ℝ)≤p := by exact_mod_cast big.trans lo.le
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000) ir

theorem dyadic_tail_loss (P : Finset ℕ) (j : ℕ) (mass : (∑ p ∈ P,(p:ℝ)⁻¹)≤4/5) :
    let k := 4+j/2
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (blockTrunc P v (2*k)-blockTrunc P v (2*k+1))/blockTrunc P v (2*k) ≤ smallLoss j := by
  let k := 4+j/2
  let n := 2*k+1
  have positive := (offset_rank_loss P k mass).1
  have loss := variable_rank_loss P k mass (by norm_num : (0:ℝ)<1/5) positive
  apply loss.trans
  have jn : j+8≤n := by dsimp [n,k]; omega
  have nine : 9≤n := by dsimp [n,k]; omega
  have fact : (9:ℕ).factorial≤n.factorial := Nat.factorial_le_factorial nine
  have fp : (0:ℝ)<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have power := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4:ℝ)/5≤1) jn
  change ((4:ℝ)/5)^n/((n.factorial:ℝ)*(1/5)) ≤ 5*((4:ℝ)/5)^(j+8)/((9:ℕ).factorial:ℝ)
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  have fc : ((9:ℕ).factorial:ℝ)≤n.factorial := by exact_mod_cast fact
  have h := mul_le_mul power fc (by norm_num : 0≤((9:ℕ).factorial:ℝ)) (by positivity)
  linarith only [h]

theorem variable_total_budget (n : ℕ) :
    (∑ i ∈ range 10,topLoss i)+(∑ j ∈ range n,smallLoss j) ≤ 511/512 := by
  let r : ℝ := 4/5
  have geom (k : ℕ) : (∑ j ∈ range k,r^j)+5*r^k=5 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      dsimp only [r] at ih ⊢
      linarith only [ih]
  have bound : (∑ j ∈ range n,r^j) ≤ 5 := by
    have nonnegative : 0≤5*r^n := by dsimp only [r]; positivity
    linarith only [geom n,nonnegative]
  have tail : (∑ j ∈ range n,smallLoss j) ≤ 25*r^8/((9:ℕ).factorial:ℝ) := by
    calc
      _ = (∑ j ∈ range n,(5*r^8/((9:ℕ).factorial:ℝ))*r^j) := by
        apply sum_congr rfl
        intro j _
        simp only [smallLoss,r,pow_add]
        ring
      _ = (5*r^8/((9:ℕ).factorial:ℝ))*(∑ j ∈ range n,r^j) := (mul_sum ..).symm
      _ ≤ (5*r^8/((9:ℕ).factorial:ℝ))*5 :=
        mul_le_mul_of_nonneg_left bound (by dsimp only [r]; positivity)
      _ = _ := by ring
  apply (add_le_add (le_refl _) tail).trans
  norm_num [sum_range_succ,topLoss,topMass,topDen,topHalfOrder,r,Nat.factorial]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.band_top_mass
#print axioms Fleet687.Bonferroni.top_moment_loss
#print axioms Fleet687.Bonferroni.band_top_small
#print axioms Fleet687.Bonferroni.dyadic_tail_loss
#print axioms Fleet687.Bonferroni.variable_total_budget
