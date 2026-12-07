import BlockThreeHalves
import BlockFactorial
import BlockPartition

/-! A uniform density bound for prime blocks with reciprocal mass at most three halves. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

private theorem exp_fifteen_eighths_le_seven : Real.exp (15/8) ≤ 7 := by
  have base : Real.exp 1 ≤ (11 : ℝ)/4 := by
    linarith only [Real.exp_one_lt_d9]
  have raised : (Real.exp (15/8))^8 ≤ (7 : ℝ)^8 := by
    calc
      _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (Real.exp 1)^15 := by simp
      _ ≤ ((11 : ℝ)/4)^15 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) base 15
      _ ≤ (7 : ℝ)^8 := by norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by norm_num)).mp raised

/-- Weights at most one fifth retain at least a seventh of the product density. -/
theorem fifth_weight_density {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ v i) (small : ∀ i ∈ P, v i ≤ 1/5)
    (mass_bound : ∑ i ∈ P, v i ≤ 3/2) :
    1/7 ≤ ∏ i ∈ P, (1-v i) := by
  let density := ∏ i ∈ P, (1-v i)
  let tilted := ∏ i ∈ P, (1+(5/4)*v i)
  have tilt : tilted ≤ 7 := by
    calc
      _ ≤ Real.exp (∑ i ∈ P, (5/4)*v i) :=
        Real.prod_one_add_le_exp_sum P
          (fun i => mul_nonneg (by norm_num) (nonneg i))
      _ ≤ Real.exp (15/8) :=
        Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith only [mass_bound])
      _ ≤ 7 := exp_fifteen_eighths_le_seven
  have pos : 0 ≤ density :=
    prod_nonneg fun i hi => sub_nonneg.mpr ((small i hi).trans (by norm_num))
  have lower : 1 ≤ density*tilted := by
    calc
      1 = ∏ _i ∈ P, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ P, (1-v i)*(1+(5/4)*v i) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        have term := mul_nonneg (nonneg i)
          (show 0 ≤ 1-5*v i by linarith only [small i hi])
        nlinarith only [term]
      _ = _ := prod_mul_distrib
  have total := lower.trans (mul_le_mul_of_nonneg_left tilt pos)
  linarith only [total]

/-- Truncating a prime block at x preserves the three-halves reciprocal budget. -/
theorem scale_block_mass (x r : ℕ) :
    (∑ p ∈ scaleBlock x r, (p : ℝ)⁻¹) ≤ 3/2 := by
  have equal : scaleBlock x r =
      (tail (2^(2^r)) (2^(2*(2^r)))).filter (fun p => p ≤ x) := by
    unfold scaleBlock blockScale
    rw [pow_succ' 2 r]
  rw [equal]
  calc
    _ ≤ mass (2^(2^r)) (2^(2*(2^r))) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => by positivity)
    _ ≤ 3/2 := power_two_block_mass r

/-- Every truncated block, including the block containing the prime three,
has product density at least a seventh. -/
theorem scale_block_density (x r : ℕ) :
    1/7 ≤ ∏ p ∈ scaleBlock x r, (1-(p : ℝ)⁻¹) := by
  by_cases zero : r = 0
  · subst r
    have small_block : tail 2 4 = ({3} : Finset ℕ) := by decide
    change 1/7 ≤ ∏ p ∈ (tail 2 4).filter (fun p => p ≤ x), (1-(p : ℝ)⁻¹)
    rw [small_block]
    by_cases includes : 3 ≤ x <;> norm_num [includes]
  · have start : 4 ≤ blockScale r := by
      change (2 : ℕ)^2 ≤ 2^(2^r)
      apply Nat.pow_le_pow_right (by decide)
      have power : (2 : ℕ)^1 ≤ 2^r :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simpa using power
    apply fifth_weight_density (scaleBlock x r) (fun p => (p : ℝ)⁻¹)
      (fun p => by positivity) _ (scale_block_mass x r)
    intro p member
    have low := (mem_scaleBlock.mp member).2.1
    have five : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) five

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fifth_weight_density
#print axioms Fleet687.Bonferroni.scale_block_mass
#print axioms Fleet687.Bonferroni.scale_block_density
