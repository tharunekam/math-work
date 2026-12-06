import BlockProduct
import Mathlib

/-! Bounds for the positive and negative contributions from one dyadic block of primes. -/

namespace Fleet687.Bonferroni

open Finset

/-- A block of mass at most two has bounded tilted product, positive density,
and a uniform exponentially small bound on every elementary symmetric remainder. -/
theorem block_weight_bounds {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ v i) (small : ∀ i ∈ P, v i ≤ 1/2)
    (mass : ∑ i ∈ P, v i ≤ 2) :
    let tilted := ∏ i ∈ P, (1 + 2*v i)
    let density := ∏ i ∈ P, (1 - v i)
    tilted ≤ 81 ∧ 1/81 ≤ density ∧ ∀ s : ℕ,
      (2 : ℝ)^s * (∑ T ∈ P.powersetCard s, ∏ i ∈ T, v i) ≤ 81 := by
  classical
  let tilted := ∏ i ∈ P, (1 + 2*v i)
  let density := ∏ i ∈ P, (1 - v i)
  have tilt : tilted ≤ 81 := by
    calc
      _ ≤ Real.exp (∑ i ∈ P, 2*v i) := Real.prod_one_add_le_exp_sum P (fun i => mul_nonneg (by norm_num) (nonneg i))
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by rw [← Finset.mul_sum]; linarith)
      _ = (Real.exp 1)^4 := by simpa using Real.exp_nat_mul 1 4
      _ ≤ (3 : ℝ)^4 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 4
      _ = _ := by norm_num
  have prod_nonnegative : 0 ≤ density :=
    Finset.prod_nonneg (fun i hi => sub_nonneg.mpr ((small i hi).trans (by norm_num)))
  have at_least_one : 1 ≤ density * tilted := by
    calc
      1 = ∏ _i ∈ P, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ P, ((1 - v i)*(1 + 2*v i)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro i hi
        have positive := mul_nonneg (nonneg i) (show 0 ≤ 1-2*v i by linarith [small i hi])
        nlinarith
      _ = _ := Finset.prod_mul_distrib
  have density_bound : 1/81 ≤ density := by
    have cost := at_least_one.trans (mul_le_mul_of_nonneg_left tilt prod_nonnegative)
    linarith
  refine ⟨tilt, density_bound, fun s => ?_⟩
  rw [Finset.mul_sum]
  calc
    _ = ∑ T ∈ P.powersetCard s, ∏ i ∈ T, (2 * v i) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.prod_mul_distrib]
      simp [(mem_powersetCard.mp hT).2]
    _ ≤ ∑ T ∈ P.powerset, ∏ i ∈ T, (2 * v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun T hT => mem_powerset.mpr (mem_powersetCard.mp hT).1)
        (fun T _ _ => Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (nonneg i))
    _ = tilted := (Finset.prod_one_add P).symm
    _ ≤ 81 := tilt

/-- Bounding the sum of all relative block errors by a half retains half of
the product of the ordinary block survival densities. -/
theorem retain_half {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (density u l : ι → ℝ) (positive : ∀ i ∈ S, 0 < u i)
    (nonneg : ∀ i ∈ S, 0 ≤ density i) (upper : ∀ i ∈ S, density i ≤ u i)
    (budget : ∑ i ∈ S, (u i - l i)/u i ≤ 1/2) :
    (1/2) * (∏ i ∈ S, density i) ≤ (∏ i ∈ S, u i) -
      ∑ i ∈ S, (u i - l i) * ∏ j ∈ S.erase i, u j := by
  classical
  let U := ∏ i ∈ S, u i
  have u_nonneg : 0 ≤ U := Finset.prod_nonneg fun i h => (positive i h).le
  have sum_id : (∑ i ∈ S, (u i - l i) * ∏ j ∈ S.erase i, u j) =
      (∑ i ∈ S, (u i - l i)/u i) * U := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change _ = ((u i-l i)/u i) * ∏ j ∈ S, u j
    rw [← Finset.prod_erase_mul S u hi]
    field_simp [(positive i hi).ne'] <;> ring
  rw [sum_id]
  have error := mul_le_mul_of_nonneg_right budget u_nonneg
  have mono : (∏ i ∈ S, density i) ≤ U := Finset.prod_le_prod₀ nonneg upper
  linarith

/-- Orders 14+2j leave enough room for every block, independently of the
number of occupied dyadic scales. -/
theorem geometric_error_budget (m : ℕ) (u l : ℕ → ℝ)
    (base : ∀ j ∈ range m, 1/81 ≤ u j)
    (gap : ∀ j ∈ range m, (2 : ℝ)^(15+2*j) * (u j-l j) ≤ 81) :
    ∑ j ∈ range m, (u j-l j)/u j ≤ 1/2 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (u j-l j)/u j ≤ (1/4) * (1/4 : ℝ)^j := by
    have up : 0 < u j := lt_of_lt_of_le (by norm_num) (base j hj)
    have four : 0 < (4 : ℝ)^j := by positivity
    have scale : (2 : ℝ)^(15+2*j) = 32768*4^j := by
      rw [pow_add, pow_mul]
      norm_num
    have h := gap j hj
    rw [scale] at h
    have bounded : u j-l j ≤ 81/(32768*4^j) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [h]
    have cost : (u j-l j)/u j ≤ (81/(32768*4^j))/(1/81) :=
      (div_le_div_of_nonneg_right bounded up.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j hj))
    calc
      _ ≤ (81/(32768*4^j))/(1/81) := cost
      _ = (6561/32768) * (1/4 : ℝ)^j := by
        rw [div_pow, one_pow]
        field_simp [four.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have series (n : ℕ) : (∑ j ∈ range n, (1/4 : ℝ)^j) + (4/3)*(1/4 : ℝ)^n = 4/3 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  calc
    _ ≤ ∑ j ∈ range m, (1/4) * (1/4 : ℝ)^j := sum_le_sum each
    _ = (1/4) * ∑ j ∈ range m, (1/4 : ℝ)^j := (Finset.mul_sum ..).symm
    _ ≤ 1/2 := by
      have tail : 0 ≤ (1/4 : ℝ)^m := by positivity
      linarith [series m]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.block_weight_bounds
#print axioms Fleet687.Bonferroni.retain_half

#print axioms Fleet687.Bonferroni.geometric_error_budget
