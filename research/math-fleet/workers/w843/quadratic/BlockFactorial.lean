import BlockEnvelope

/-! Factorial bounds for the elementary symmetric sums of nonnegative weights. -/

namespace Fleet687.Bonferroni

open Finset

def rankMass {ι : Type*} (P : Finset ι) (v : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard k, ∏ i ∈ T, v i

private theorem rankMass_insert {ι : Type*} [DecidableEq ι] (P : Finset ι) (p : ι)
    (outside : p ∉ P) (v : ι → ℝ) (k : ℕ) :
    rankMass (insert p P) v (k+1) = rankMass P v (k+1) + v p * rankMass P v k := by
  unfold rankMass
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_powerset_insert outside, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro T member
  have fresh : p ∉ T := fun h => outside ((mem_powerset.mp member) h)
  rw [card_insert_of_notMem fresh, prod_insert fresh]
  by_cases rank : T.card = k
  · rw [if_pos rank, if_pos (by omega : T.card+1=k+1)]
  · rw [if_neg rank, if_neg (by omega : T.card+1 ≠ k+1), mul_zero]

private theorem linear_binomial (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    a^(k+1) + (k+1 : ℕ)*a^k*b ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have extra : 0 ≤ ((k : ℝ)+1)*a^k*b^2 := by positivity
    calc
      _ ≤ (a^(k+1)+((k+1 : ℕ) : ℝ)*a^k*b)*(a+b) := by
        push_cast
        rw [pow_succ a (k+1), pow_succ a k]
        nlinarith only [extra]
      _ ≤ (a+b)^(k+1)*(a+b) := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = _ := (pow_succ (a+b) (k+1)).symm

/-- Each squarefree rank-k term appears k! times among the positive terms
in the kth power of the total mass. An insertion argument avoids enumerating permutations. -/
theorem factorial_rankMass {ι : Type*} (P : Finset ι) (v : ι → ℝ) (nonneg : ∀ i, 0 ≤ v i) (k : ℕ) :
    (k.factorial : ℝ)*rankMass P v k ≤ (∑ i ∈ P, v i)^k := by
  classical
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [rankMass]
    | succ k =>
      have no_sets : Finset.powersetCard (k+1) (∅ : Finset ι) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [rankMass, no_sets]
  | @insert p P outside ih =>
    cases k with
    | zero => simp [rankMass]
    | succ k =>
      let A := ∑ i ∈ P, v i
      have ap : 0 ≤ A := sum_nonneg fun i _ => nonneg i
      have high := ih (k+1)
      have low := mul_le_mul_of_nonneg_left (ih k)
        (mul_nonneg (by positivity : 0 ≤ ((k+1 : ℕ) : ℝ)) (nonneg p))
      rw [rankMass_insert P p outside v k, sum_insert outside]
      calc
        _ ≤ A^(k+1) + ((k+1 : ℕ) : ℝ)*A^k*v p := by
          change ((k+1).factorial : ℝ)*(rankMass P v (k+1) + v p*rankMass P v k) ≤ _
          have fac : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ)*(k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          change ((k+1).factorial : ℝ)*rankMass P v (k+1) ≤ A^(k+1) at high
          change ((k+1 : ℕ) : ℝ)*v p*((k.factorial : ℝ)*rankMass P v k) ≤ _ at low
          rw [fac] at high ⊢
          linarith only [high, low]
        _ ≤ (A+v p)^(k+1) := linear_binomial A (v p) ap (nonneg p) k
        _ = _ := by rw [add_comm A]

/-- Odd primes have reciprocal at most a third. Their block density exceeds
1/27 when the total reciprocal mass is at most two. -/
theorem odd_block_density {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ v i) (small : ∀ i ∈ P, v i ≤ 1/3) (mass : ∑ i ∈ P, v i ≤ 2) :
    1/27 ≤ ∏ i ∈ P, (1-v i) := by
  let density := ∏ i ∈ P, (1-v i)
  let tilted := ∏ i ∈ P, (1+(3/2)*v i)
  have tilt : tilted ≤ 27 := by
    calc
      _ ≤ Real.exp (∑ i ∈ P, (3/2)*v i) :=
        Real.prod_one_add_le_exp_sum P (fun i => mul_nonneg (by norm_num) (nonneg i))
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith)
      _ = (Real.exp 1)^3 := by simp
      _ ≤ (3 : ℝ)^3 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 3
      _ = 27 := by norm_num
  have pos : 0 ≤ density := prod_nonneg fun i hi => sub_nonneg.mpr ((small i hi).trans (by norm_num))
  have lower : 1 ≤ density*tilted := by
    calc
      1 = ∏ _i ∈ P, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ P, (1-v i)*(1+(3/2)*v i) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        have posTerm := mul_nonneg (nonneg i) (show 0 ≤ 1-3*v i by linarith [small i hi])
        nlinarith
      _ = _ := prod_mul_distrib
  have total := lower.trans (mul_le_mul_of_nonneg_left tilt pos)
  linarith

/-- The factorial tail at orders 7,9,11,... decays by at least a factor of
eighteen on each step. The constants are exact at index zero. -/
theorem factorial_decay (j : ℕ) :
    35*27*2^(7+2*j)*18^j ≤ 24*(7+2*j).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    let s := 7+2*j
    have curve : 72 ≤ (s+2)*(s+1) := by
      have hs : 7 ≤ s := by dsimp [s]; omega
      exact Nat.mul_le_mul (by omega : 9 ≤ s+2) (by omega : 8 ≤ s+1)
    have scale : 7+2*(j+1) = s+2 := by dsimp [s]; omega
    rw [scale, pow_add 2 s 2, pow_succ 18 j]
    calc
      _ = 72*(35*27*2^s*18^j) := by ring
      _ ≤ 72*(24*s.factorial) := Nat.mul_le_mul_left 72 ih
      _ ≤ ((s+2)*(s+1))*(24*s.factorial) := Nat.mul_le_mul_right _ curve
      _ = 24*(s+2).factorial := by
        rw [Nat.factorial_succ (s+1), Nat.factorial_succ s]
        ring

/-- A quarter of the positive density survives when the lowest even
truncation order is six. -/
theorem factorial_relative_budget (m : ℕ) (u l : ℕ → ℝ)
    (base : ∀ j ∈ range m, 1/27 ≤ u j)
    (gap : ∀ j ∈ range m, ((7+2*j).factorial : ℝ)*(u j-l j) ≤ 2^(7+2*j)) :
    (∑ j ∈ range m, (u j-l j)/u j) ≤ 3/4 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (u j-l j)/u j ≤ (24/35)*(1/18 : ℝ)^j := by
    let s := 7+2*j
    have pos : 0 < u j := lt_of_lt_of_le (by norm_num) (base j hj)
    have fp : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have cap : u j-l j ≤ (2 : ℝ)^s/(s.factorial : ℝ) := by
      apply (le_div_iff₀ fp).mpr
      simpa only [s, mul_comm (u j-l j)] using gap j hj
    have num : (35 : ℝ)*27*2^s*18^j ≤ 24*(s.factorial : ℝ) := by
      exact_mod_cast factorial_decay j
    calc
      _ ≤ ((2 : ℝ)^s/(s.factorial : ℝ))/(1/27) :=
        (div_le_div_of_nonneg_right cap pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j hj))
      _ = (27*2^s)/(s.factorial : ℝ) := by ring
      _ ≤ 24/(35*(18 : ℝ)^j) := (div_le_div_iff₀ fp (by positivity)).mpr (by linarith only [num])
      _ = _ := by
        rw [div_pow, one_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have series (n : ℕ) :
      (∑ j ∈ range n, (1/18 : ℝ)^j) + (18/17)*(1/18 : ℝ)^n = 18/17 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, pow_succ]; linarith
  calc
    _ ≤ ∑ j ∈ range m, (24/35)*(1/18 : ℝ)^j := sum_le_sum each
    _ = (24/35)*∑ j ∈ range m, (1/18 : ℝ)^j := (mul_sum ..).symm
    _ ≤ 3/4 := by
      have tail : 0 ≤ (1/18 : ℝ)^m := by positivity
      linarith [series m]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.factorial_rankMass
#print axioms Fleet687.Bonferroni.odd_block_density

#print axioms Fleet687.Bonferroni.factorial_decay
#print axioms Fleet687.Bonferroni.factorial_relative_budget
