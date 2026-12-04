import Mathlib

open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

private theorem exp_neg_sandwich {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have hre : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos (by linarith only [Real.add_one_le_exp x])
  constructor
  · calc
      x / (1 + x) = 1 - 1 / (1 + x) := by
        field_simp
        ring
      _ ≤ _ := by linarith only [hre]
  · linarith only [Real.add_one_le_exp (-x)]

theorem tendsto_scale_exp_defect {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - Real.exp (-(j / (n + 1)))))
      atTop (𝓝 j) := by
  have hx : Tendsto (fun n : ℕ => j / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j
  have hlow : Tendsto (fun n : ℕ => j / (1 + j / ((n : ℝ) + 1))) atTop (𝓝 j) := by
    have hu : Tendsto (fun n : ℕ => 1 + j / ((n : ℝ) + 1)) atTop (𝓝 (1 + (0 : ℝ))) :=
      tendsto_const_nhds.add hx
    simpa [Pi.div_def] using (tendsto_const_nhds (x := j)).div hu (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    have hl := (exp_neg_sandwich (div_nonneg hj.le hw.le)).1
    calc
      _ = ((n : ℝ) + 1) * ((j / (n + 1)) / (1 + j / (n + 1))) := by
        rw [← mul_div_assoc]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hw.le
  · intro n
    have hw : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ((n : ℝ) + 1) * (j / (n + 1)) :=
        mul_le_mul_of_nonneg_left (exp_neg_sandwich (div_nonneg hj.le hw.le)).2 hw.le
      _ = _ := by field_simp

theorem tendsto_exp_quadratic_power {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ) + 1))) ^ (h * (n+1)^2))
      atTop (𝓝 0) := by
  let b : ℝ := Real.exp (-(j * (h : ℝ)))
  have hb₀ : 0 ≤ b := (Real.exp_pos _).le
  have hb₁ : b < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (mul_pos hj (by exact_mod_cast hh))
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁
  have hb' : Tendsto (fun n : ℕ => b ^ (n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hb.mul_const b
  convert hb' using 1
  funext n
  dsimp [b]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  have hw : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem geom_scale_identity (w r : ℝ) (hw : w ≠ 0) (hr : r < 1) (T : ℕ) :
    (1 / w) * (∑ n ∈ Finset.range T, r^(n+1)) =
      (r * (1-r^T)) / (w * (1-r)) := by
  have hd : 1-r ≠ 0 := (sub_pos.mpr hr).ne'
  have hg : (∑ n ∈ Finset.range T, r^(n+1)) = r * (∑ n ∈ Finset.range T, r^n) := by
    simp only [pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hg, ← geom_sum_mul_neg r T]
  field_simp

/-- The normalization used by Abel summation at both cutoffs W² and H W². -/
theorem tendsto_scaled_geom_quadratic {j : ℝ} (hj : 0 < j) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ)+1)) *
      ∑ i ∈ Finset.range (h*(n+1)^2), Real.exp (-(j / ((n : ℝ)+1)))^(i+1))
      atTop (𝓝 (1 / j)) := by
  have hx : Tendsto (fun n : ℕ => -(j / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul j).neg
  have hr : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hx
  have hnum : Tendsto (fun n : ℕ => Real.exp (-(j / ((n : ℝ)+1))) *
      (1 - Real.exp (-(j / ((n : ℝ)+1)))^(h*(n+1)^2))) atTop (𝓝 (1*(1-0) : ℝ)) :=
    hr.mul (tendsto_const_nhds.sub (tendsto_exp_quadratic_power hj hh))
  have hquot := hnum.div (tendsto_scale_exp_defect hj) hj.ne'
  have heq (n : ℕ) := geom_scale_identity ((n : ℝ)+1) (Real.exp (-(j / ((n : ℝ)+1))))
    (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hj (by positivity)))) (h*(n+1)^2)
  simp_rw [heq]
  simpa [Pi.div_def] using hquot

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.tendsto_scale_exp_defect
#print axioms OMA.CoinAnalytic489584.tendsto_exp_quadratic_power
#print axioms OMA.CoinAnalytic489584.tendsto_scaled_geom_quadratic
