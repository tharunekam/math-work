import BlockMoments

/-! Stronger relative error estimates when block orders begin at ten. -/

namespace Fleet687.Bonferroni

open Finset

/-- Tilting each reciprocal by three bounds the next elementary symmetric
moment by 729/3^s whenever the block has total reciprocal mass at most two. -/
theorem triple_tilt {ι : Type*} (P : Finset ι) (v : ι → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (mass : ∑ i ∈ P, v i ≤ 2) (s : ℕ) :
    (3 : ℝ)^s*(∑ T ∈ P.powersetCard s, ∏ i ∈ T, v i) ≤ 729 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ T ∈ P.powersetCard s, ∏ i ∈ T, (3*v i) := by
      apply sum_congr rfl
      intro T member
      rw [prod_mul_distrib]
      simp [(mem_powersetCard.mp member).2]
    _ ≤ ∑ T ∈ P.powerset, ∏ i ∈ T, (3*v i) :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
        (fun T _ _ => prod_nonneg fun i _ => mul_nonneg (by norm_num) (nonneg i))
    _ = ∏ i ∈ P, (1+3*v i) := (prod_one_add P).symm
    _ ≤ Real.exp (∑ i ∈ P, 3*v i) :=
      Real.prod_one_add_le_exp_sum P (fun i => mul_nonneg (by norm_num) (nonneg i))
    _ ≤ Real.exp 6 := Real.exp_le_exp.mpr (by rw [← Finset.mul_sum]; linarith)
    _ = (Real.exp 1)^6 := by simpa using Real.exp_nat_mul 1 6
    _ ≤ (3 : ℝ)^6 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 6
    _ = 729 := by norm_num

/-- All relative errors at even orders 10+2j cost at most three eighths. -/
theorem smaller_block_budget (m : ℕ) (u l : ℕ → ℝ)
    (base : ∀ j ∈ range m, 1/81 ≤ u j)
    (gap : ∀ j ∈ range m, (3 : ℝ)^(11+2*j)*(u j-l j) ≤ 729) :
    ∑ j ∈ range m, (u j-l j)/u j ≤ 3/8 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (u j-l j)/u j ≤ (1/3)*(1/9 : ℝ)^j := by
    have up : 0 < u j := lt_of_lt_of_le (by norm_num) (base j hj)
    have nine : 0 < (9 : ℝ)^j := by positivity
    have scale : (3 : ℝ)^(11+2*j) = 177147*9^j := by rw [pow_add, pow_mul]; norm_num
    have h := gap j hj
    rw [scale] at h
    have cap : u j-l j ≤ 729/(177147*9^j) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [h]
    calc
      _ ≤ (729/(177147*9^j))/(1/81) :=
        (div_le_div_of_nonneg_right cap up.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j hj))
      _ = _ := by rw [div_pow, one_pow]; field_simp [nine.ne'] <;> ring
  have series (n : ℕ) :
      (∑ j ∈ range n, (1/9 : ℝ)^j) + (9/8)*(1/9 : ℝ)^n = 9/8 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  calc
    _ ≤ ∑ j ∈ range m, (1/3)*(1/9 : ℝ)^j := sum_le_sum each
    _ = (1/3)*∑ j ∈ range m, (1/9 : ℝ)^j := (Finset.mul_sum ..).symm
    _ ≤ 3/8 := by
      have tail : 0 ≤ (1/9 : ℝ)^m := by positivity
      linarith [series m]

/-- At general even order 2a+2j the exact remaining exponent is linear in a and m. -/
theorem general_block_exponents (a m : ℕ) :
    (∑ j ∈ range m, (2*a+1+2*j)*2^(m-j)) + (4*m+4*a+6) = (4*a+6)*2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have doubled : (∑ j ∈ range m, (2*a+1+2*j)*2^(m+1-j)) =
        2*∑ j ∈ range m, (2*a+1+2*j)*2^(m-j) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have small := mem_range.mp hj
      rw [show m+1-j = (m-j)+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, doubled, show m+1-m = 1 by omega, pow_one, pow_succ]
    calc
      _ = 2*((∑ j ∈ range m, (2*a+1+2*j)*2^(m-j)) + (4*m+4*a+6)) := by ring
      _ = _ := by rw [ih]; ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.triple_tilt
#print axioms Fleet687.Bonferroni.smaller_block_budget
#print axioms Fleet687.Bonferroni.general_block_exponents
