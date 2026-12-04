module

public import PrimeIdealMass

@[expose] public section

namespace ProfiniteDomain.MassEstimates

open Filter Topology IsDedekindDomain
open ProfiniteDomain.PrimeIdealMass
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

/-- A single summable error majorant preserves the logarithmic mass limit. -/
theorem tendsto_normalized_tsum_of_summable_error {ι : Type*}
    (x y : ℝ → ι → ℝ) (b : ι → ℝ) (c : ℝ) (hb : Summable b)
    (hy : ∀ t > 0, Summable (y t))
    (herror : ∀ t > 0, ∀ i, |x t i - y t i| ≤ b i)
    (hlim : Tendsto (fun t : ℝ => (∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c) := by
  have hd (t : ℝ) (ht : 0 < t) : Summable (fun i => x t i - y t i) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hx (t : ℝ) (ht : 0 < t) : Summable (x t) :=
    ((hd t ht).add (hy t ht)).congr (fun i => sub_add_cancel (x t i) (y t i))
  have hbound (t : ℝ) (ht : 0 < t) :
      |(∑' i, x t i) - ∑' i, y t i| ≤ ∑' i, b i := by
    calc
      _ ≤ ∑' i, |x t i - y t i| := by
        simpa only [Real.norm_eq_abs, (hx t ht).tsum_sub (hy t ht)] using
          norm_tsum_le_tsum_norm ((hd t ht).norm)
      _ ≤ ∑' i, b i := by
        have hn := (hd t ht).norm
        simpa only [Real.norm_eq_abs] using
          hn.tsum_le_tsum
            (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hu : Tendsto (fun t : ℝ => (∑' i, b i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t)| ≤
        (∑' i, b i) / Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)] with t ht hl
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hbound t ht) hl.le
  have herr : Tendsto
      (fun t : ℝ => ((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hu.neg) hu ?_ ?_
    · exact he.mono fun t h => (abs_le.mp h).1
    · exact he.mono fun t h => (abs_le.mp h).2
  have h := herr.add hlim
  rw [zero_add] at h
  apply h.congr
  intro t
  dsimp only
  ring

theorem higher_prime_powers_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Summable (fun n : ℕ => primeWeight K t p ^ (n + 2)) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  simpa only [pow_add] using
    (summable_geometric_of_norm_lt_one hn).mul_right (primeWeight K t p ^ 2)

theorem higher_prime_powers_bound (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (∑' n : ℕ, primeWeight K t p ^ (n + 2)) ≤
      2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hu : (1 - primeWeight K t p)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith [hs.2])).2 (by linarith [hs.2])
  calc
    _ = (1 - primeWeight K t p)⁻¹ * primeWeight K t p ^ 2 := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hn]
    _ ≤ 2 * primeWeight K t p ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ ≤ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (primeWeight_square_le K t ht p) (by norm_num)

/-- Uniformly bounded normalized degree coefficients have a square-norm majorant
for their entire contribution in degrees at least two. -/
theorem bounded_higher_prime_powers (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * primeWeight K t p ^ (n + 2)) ∧
    0 ≤ (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ∧
    (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ≤
      2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hx := (primeWeight_small K t ht p).1
  have h0 (n : ℕ) : 0 ≤ a n * primeWeight K t p ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) :
      a n * primeWeight K t p ^ (n + 2) ≤ M * primeWeight K t p ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hm := (higher_prime_powers_summable K t ht p).mul_left M
  have hs := Summable.of_nonneg_of_le h0 hle hm
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * primeWeight K t p ^ (n + 2) := hs.tsum_le_tsum hle hm
    _ = M * ∑' n : ℕ, primeWeight K t p ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (higher_prime_powers_bound K t ht p) hM
    _ = _ := by ring

/-- A square-root point-count error and the higher-degree square-norm tail are
both summable over the actual primes of a number field. -/
theorem summable_arithmetic_error (K : Type) [Field K] [NumberField K] (C M : ℝ) :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
        2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) := by
  have hhalf := (summable_absNorm_rpow K (σ := (3 / 2 : ℝ)) (by norm_num)).comp_injective
    (primeIdeal_injective K)
  exact (hhalf.mul_left C).add ((primeSquareMajorant_summable K).mul_left (2 * M))

theorem arithmetic_mass_order_one_of_error (K : Type) [Field K] [NumberField K]
    (A : ℝ → HeightOneSpectrum (NumberField.RingOfIntegers K) → ℝ) (C M : ℝ)
    (herror : ∀ t > 0, ∀ p,
      |A t p - primeWeight K t p| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :
    Tendsto (fun t : ℝ => (∑' p, A t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
  tendsto_normalized_tsum_of_summable_error A (primeWeight K) _ 1
    (summable_arithmetic_error K C M) (primeWeight_summable K)
    herror (primeIdeal_mass_order_one K)

end ProfiniteDomain.MassEstimates
