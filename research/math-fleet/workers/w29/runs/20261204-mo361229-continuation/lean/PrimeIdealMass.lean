module

public import DedekindEuler
public import DedekindPole

@[expose] public section

namespace ProfiniteDomain.PrimeIdealMass

open Filter Topology IsDedekindDomain
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

noncomputable def primeWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Ideal.absNorm p.asIdeal : ℝ) ^ (-(t + 1))

theorem primeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) => p.asIdeal) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem primeWeight_small (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ primeWeight K t p ∧ primeWeight K t p ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  have hpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  unfold primeWeight
  calc
    _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by nlinarith)

theorem primeWeight_square_le (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (primeWeight K t p)^2 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  unfold primeWeight
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (-(t + 1)) 2]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)

theorem primeWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (primeWeight K t) :=
  (summable_absNorm_rpow K (show 1 < t + 1 by linarith)).comp_injective
    (primeIdeal_injective K)

theorem primeSquareMajorant_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
  (summable_absNorm_rpow K (σ := 2) (by norm_num)).comp_injective
    (primeIdeal_injective K)

/-- The actual Dedekind function is the exponential of the real Euler logarithm. -/
theorem dedekind_real_euler (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t) :
    Real.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      -Real.log (1 - primeWeight K t p)) =
      ProfiniteDomain.ArithmeticPole.shiftedDedekindReal K t := by
  have hs : 1 < (((t + 1 : ℝ) : ℂ)).re := by simpa using (show 1 < t + 1 by linarith)
  have heuler :
      NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ) =
      Complex.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) := by
    rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
    exact congrArg Complex.exp
      ((RiemannJensen.dedekindPrimesEquiv K).tsum_eq
        (fun P => -Complex.log
          (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))))).symm
  have hterm (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))) =
        ((-Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    have hcp : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)) =
        (primeWeight K t p : ℂ) := by
      simpa only [primeWeight, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow (Nat.cast_nonneg (Ideal.absNorm p.asIdeal)) (-(t + 1))).symm
    rw [hcp]
    have hnonneg : 0 ≤ 1 - primeWeight K t p := by
      have h := (primeWeight_small K t ht p).2
      linarith
    simpa only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] using
      congrArg Neg.neg (Complex.ofReal_log hnonneg).symm
  have hsum :
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) =
      ((∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hsum, ← Complex.ofReal_exp] at heuler
  have hr := congrArg Complex.re heuler
  simpa only [Complex.ofReal_re, ProfiniteDomain.ArithmeticPole.shiftedDedekindReal] using hr.symm

/-- Each number field contributes exactly one logarithmic unit of prime-ideal mass. -/
theorem primeIdeal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K), primeWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp
        (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
          -Real.log (1 - primeWeight K t p))) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply (ProfiniteDomain.ArithmeticPole.dedekind_real_residue K).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pow_one, dedekind_real_euler K t ht]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.first_terms_of_pole
      (primeWeight K)
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) 1
      (NumberField.dedekindZeta_residue_pos K)
      (primeSquareMajorant_summable K) (primeWeight_small K)
      (primeWeight_square_le K) (primeWeight_summable K) hpole)

end ProfiniteDomain.PrimeIdealMass
