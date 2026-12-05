import AcceptedAbscissa
import Batteries.Tactic.OpenPrivate

/-!
A reciprocal for the elliptic-curve Dirichlet series in its half-plane of absolute convergence.
The Hasse root bounds, coefficient lemmas and original convergence theorem are the credited
results of @carterleffen's #4069, retained for arbitrary number fields by @joaonevess in #143895.
This module compares paired finite Euler products and applies the bounds to the local polynomials.
For the classical Euler product over a number field, see B. Gross, Lectures on the Conjecture of
Birch and Swinnerton-Dyer, Lecture 2, §1, https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf.
-/

open WeierstrassCurve NumberField IsDedekindDomain ArithmeticFunction Filter
open scoped Classical

namespace WPReciprocal

open private local_reciprocal_roots coeff_linear_bound coeff_product_bound from AcceptedAbscissa

private theorem inverse_local_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (n : ℕ) :
    |(((W.localPolynomial R : PowerSeries ℤ).coeff n : ℤ) : ℝ)| ≤
      (n + 1 : ℝ) * Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ^ n := by
  obtain ⟨α, β, hα, hβ, hp⟩ := local_reciprocal_roots (R := R) W
  let P := PowerSeries.map (Int.castRingHom ℂ) (W.localPolynomial R : PowerSeries ℤ)
  have hn : |(((W.localPolynomial R : PowerSeries ℤ).coeff n : ℤ) : ℝ)| = ‖P.coeff n‖ := by
    simp [P, Complex.norm_intCast]
  rw [hn, show P = _ from hp]
  apply coeff_product_bound _ _ (Real.sqrt_nonneg _)
  · intro m
    exact (coeff_linear_bound α m).trans (pow_le_pow_left₀ (norm_nonneg _) hα m)
  · intro m
    exact (coeff_linear_bound β m).trans (pow_le_pow_left₀ (norm_nonneg _) hβ m)

/-- Inverse local power series give inverse global formal Dirichlet series, also when
several primes of the number field have the same underlying ideal norm. -/
theorem euler_mul_inverse {ι : Type*} (q : ι → ℕ) [Northcott q] (F G : ι → PowerSeries ℤ)
    (hF : ∀ i, (F i).constantCoeff = 1) (hG : ∀ i, (G i).constantCoeff = 1)
    (hmul : ∀ i, F i * G i = 1) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) *
      eulerProduct (fun i ↦ ofPowerSeries (q i) (G i)) = 1 := by
  classical
  let A (i : ι) := ofPowerSeries (q i) (F i)
  let B (i : ι) := ofPowerSeries (q i) (G i)
  ext n
  obtain ⟨S, hS⟩ := ((eventually_all_finset (Finset.range (n+1))).2 fun k _ ↦
    (tendsTo_eulerProduct_ofPowerSeries q F hF k).and
      (tendsTo_eulerProduct_ofPowerSeries q G hG k)).exists
  have hprod : (∏ i ∈ S, A i) * (∏ i ∈ S, B i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by simp [A, B, ← map_mul, hmul]
  calc
    (eulerProduct A * eulerProduct B) n = ((∏ i ∈ S, A i) * (∏ i ∈ S, B i)) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h₁ := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hk)
      have h₂ := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hk)
      exact congrArg₂ (· * ·) (hS _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h₁))).1.symm
        (hS _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h₂))).2.symm
    _ = _ := by rw [hprod]

variable {K : Type*} [Field K] [NumberField K]

noncomputable def inverseCoefficients (W : WeierstrassCurve K) : ArithmeticFunction ℤ :=
  eulerProduct fun v : HeightOneSpectrum (𝓞 K) ↦ ofPowerSeries v.asIdeal.absNorm
    (((W⁄(v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) : PowerSeries ℤ)

private theorem polynomial_constant {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    (W : WeierstrassCurve V) : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
  unfold localPolynomial
  split_ifs <;> simp

theorem inverse_summable (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ inverseCoefficients W) s := by
  apply BSDResearch.eulerProduct_summable_of_hasse _ (fun v ↦ polynomial_constant _) _ hs
  intro v m
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [← BSDResearch.local_card_eq_norm v, mul_pow]
  exact (inverse_local_bound (R := v.adicCompletionIntegers K) (W⁄(v.adicCompletion K)) m).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast m.lt_two_pow_self.succ_le) (by positivity))

theorem coefficients_mul_inverse (W : WeierstrassCurve K) : W.LFunction * inverseCoefficients W = 1 := by
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) := by
    simpa only [BSDResearch.local_card_eq_norm] using (BSDResearch.local_card_northcott (K := K))
  unfold WeierstrassCurve.LFunction localEulerFactor inverseCoefficients
  simp only [BSDResearch.local_card_eq_norm]
  apply euler_mul_inverse
  · intro v
    simp [localPowerSeries]
  · intro v
    exact polynomial_constant _
  · intro v
    exact PowerSeries.invOfUnit_mul _ _ (polynomial_constant _)

/-- A separately absolutely convergent reciprocal Dirichlet series on the entire WP matching region. -/
theorem LSeries_mul_inverse (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    W.LSeries s * LSeries ((↑) ∘ inverseCoefficients W) s = 1 := by
  have hc : (W.LFunction : ArithmeticFunction ℂ) * (inverseCoefficients W : ArithmeticFunction ℂ) = 1 := by
    rw [← intCoe_mul, coefficients_mul_inverse, intCoe_one]
  have hf := BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs
  have hg := inverse_summable W hs
  calc
    _ = LSeries ((W.LFunction : ArithmeticFunction ℂ) * (inverseCoefficients W : ArithmeticFunction ℂ)) s :=
      (ArithmeticFunction.LSeries_mul' (f := (W.LFunction : ArithmeticFunction ℂ))
        (g := (inverseCoefficients W : ArithmeticFunction ℂ)) hf hg).symm
    _ = _ := by simp only [hc, ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply]

theorem LSeries_ne_zero (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) : W.LSeries s ≠ 0 := by
  intro hz
  simpa [hz] using LSeries_mul_inverse W hs

end WPReciprocal

#print axioms WPReciprocal.euler_mul_inverse
#print axioms WPReciprocal.inverse_summable
#print axioms WPReciprocal.LSeries_mul_inverse
#print axioms WPReciprocal.LSeries_ne_zero
