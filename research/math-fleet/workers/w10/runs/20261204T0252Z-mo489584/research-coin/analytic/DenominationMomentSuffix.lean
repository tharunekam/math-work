-- Append after FiniteLaplace, HistogramSuffix, WordSandwichSuffix,
-- AbelLimitSuffix, and GeometricScale (omit the repeated Mathlib imports).
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- The asymptotic slope of the actual cumulative H-word count determines
each exponential moment of the rescaled, finite set of denominations. -/
theorem tendsto_denomination_moment (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    {j : ℝ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) *
      ∑ s ∈ denomPrefix D ((n+1)^2), Real.exp (-(j / ((n : ℝ)+1))) ^ s)
      atTop (𝓝 ((c * (1 / j)) ^ (H⁻¹ : ℝ))) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  let r (n : ℕ) : ℝ := Real.exp (-(j / ((n : ℝ)+1)))
  let B (n : ℕ) : ℝ := (orderedPrefix D H n).card
  let F (n : ℕ) : ℝ := ∑ s ∈ denomPrefix D ((n+1)^2), r n ^ s
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 ≤ r n := (Real.exp_pos _).le
  have hr' (n : ℕ) : r n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf (n : ℕ) : 0 ≤ F n := Finset.sum_nonneg (fun s _ => pow_nonneg (hr _) s)
  have hcut {h : ℕ} (hh : 0 < h) :
      Tendsto (fun n : ℕ => a n * weightedPrefix (r n) (h*(n+1)^2) B)
        atTop (𝓝 (c * (1 / j))) :=
    tendsto_weightedPrefix_of_affine_error B c hB a r (fun n => h*(n+1)^2)
      (1 / j) ha hr hr' tendsto_one_div_add_atTop_nhds_zero_nat (tendsto_scaled_geom_quadratic hj hh)
  have hlo : Tendsto (fun n : ℕ => a n * weightedPrefix (r n) ((n+1)^2) B)
      atTop (𝓝 (c * (1 / j))) := by
    simpa only [one_mul] using hcut (h := 1) (by decide)
  have hs (n : ℕ) := word_laplace_sandwich D H ((n+1)^2) (hr n)
  have hpow : Tendsto (fun n : ℕ => a n * F n ^ H) atTop (𝓝 (c * (1 / j))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (hcut hH)
      (fun n => mul_le_mul_of_nonneg_left (hs n).1 (ha n))
      (fun n => mul_le_mul_of_nonneg_left (hs n).2 (ha n))
  have he (n : ℕ) : (a n * F n ^ H) ^ (H⁻¹ : ℝ) = (a n) ^ (H⁻¹ : ℝ) * F n := by
    rw [Real.mul_rpow (ha n) (pow_nonneg (hf n) H), Real.pow_rpow_inv_natCast (hf n) hH.ne']
  have ht := hpow.rpow_const (p := (H⁻¹ : ℝ)) (Or.inr (by positivity))
  simpa only [he] using ht

/-- The same limit in the variables of the polynomial test: each kth
monomial supplies the exponential rate k+1. -/
theorem tendsto_denomination_monomial (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    (c : ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ) + 1)) ^ (H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        Real.exp (-((s : ℝ) / (n+1))) ^ k)
      atTop (𝓝 ((c * (1 / ((k : ℝ)+1))) ^ (H⁻¹ : ℝ))) := by
  have ht := tendsto_denomination_moment D hH c hB (j := (k : ℝ)+1) (by positivity)
  have he (n s : ℕ) : Real.exp (-((s : ℝ) / (n+1))) *
      Real.exp (-((s : ℝ) / (n+1))) ^ k = Real.exp (-(((k : ℝ)+1) / (n+1))) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  convert ht using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, he]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.tendsto_denomination_moment
#print axioms OMA.CoinAnalytic489584.tendsto_denomination_monomial
