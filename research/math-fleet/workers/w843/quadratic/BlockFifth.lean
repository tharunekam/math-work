import BlockSeventh

/-! Lower density for the paired Bonferroni blocks. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

private theorem exp_fiftyone_thirtyseconds_le_five : Real.exp (51/32) ≤ 5 := by
  have base : Real.exp 1 ≤ (68 : ℝ)/25 := by
    linarith only [Real.exp_one_lt_d9]
  have raised : (Real.exp (51/32))^32 ≤ (5 : ℝ)^32 := by
    calc
      _ = Real.exp 51 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (Real.exp 1)^51 := by simp
      _ ≤ ((68 : ℝ)/25)^51 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) base 51
      _ ≤ (5 : ℝ)^32 := by norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by norm_num)).mp raised

/-- Weights at most one seventeenth retain at least a fifth of the product density. -/
theorem seventeenth_weight_density {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ v i) (small : ∀ i ∈ P, v i ≤ 1/17)
    (mass_bound : ∑ i ∈ P, v i ≤ 3/2) :
    1/5 ≤ ∏ i ∈ P, (1-v i) := by
  let density := ∏ i ∈ P, (1-v i)
  let tilted := ∏ i ∈ P, (1+(17/16)*v i)
  have tilt : tilted ≤ 5 := by
    calc
      _ ≤ Real.exp (∑ i ∈ P, (17/16)*v i) :=
        Real.prod_one_add_le_exp_sum P
          (fun i => mul_nonneg (by norm_num) (nonneg i))
      _ ≤ Real.exp (51/32) :=
        Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith only [mass_bound])
      _ ≤ 5 := exp_fiftyone_thirtyseconds_le_five
  have pos : 0 ≤ density :=
    prod_nonneg fun i hi => sub_nonneg.mpr ((small i hi).trans (by norm_num))
  have lower : 1 ≤ density*tilted := by
    calc
      1 = ∏ _i ∈ P, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ P, (1-v i)*(1+(17/16)*v i) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        have term := mul_nonneg (nonneg i)
          (show 0 ≤ 1-17*v i by linarith only [small i hi])
        nlinarith only [term]
      _ = _ := prod_mul_distrib
  have total := lower.trans (mul_le_mul_of_nonneg_left tilt pos)
  linarith only [total]

/-- All dyadic sieve blocks have product density at least a fifth. -/
theorem scale_block_fifth (x r : ℕ) :
    1/5 ≤ ∏ p ∈ scaleBlock x r, (1-(p : ℝ)⁻¹) := by
  by_cases zero : r=0
  · subst r
    have small_block : tail 2 4 = ({3} : Finset ℕ) := by decide
    change 1/5 ≤ ∏ p ∈ (tail 2 4).filter (fun p => p ≤ x), (1-(p : ℝ)⁻¹)
    rw [small_block]
    by_cases includes : 3 ≤ x <;> norm_num [includes]
  · by_cases one : r=1
    · subst r
      have small_block : tail 4 16 = ({5,7,11,13} : Finset ℕ) := by decide
      change 1/5 ≤ ∏ p ∈ (tail 4 16).filter (fun p => p ≤ x), (1-(p : ℝ)⁻¹)
      rw [small_block]
      by_cases p5 : 5 ≤ x <;> by_cases p7 : 7 ≤ x <;>
        by_cases p11 : 11 ≤ x <;> by_cases p13 : 13 ≤ x <;>
        norm_num [p5,p7,p11,p13]
    · have start : 16 ≤ blockScale r := by
        change (2 : ℕ)^(2^2) ≤ 2^(2^r)
        exact Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (by omega))
      apply seventeenth_weight_density (scaleBlock x r) (fun p => (p : ℝ)⁻¹)
        (fun p => by positivity) _ (scale_block_mass x r)
      intro p member
      have low := (mem_scaleBlock.mp member).2.1
      have positive : (17 : ℝ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
      simpa only [one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 17) positive

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.seventeenth_weight_density
#print axioms Fleet687.Bonferroni.scale_block_fifth
