import WPFiniteEulerCorrection

/-!
Deletion of finitely many places from the formal arithmetic Euler product. We compare stabilized
finite products coefficient by coefficient to allow distinct primes of the same norm, and then
compute the Dirichlet series of each finite local polynomial by its support on powers of the norm.
This uses the original Hasse and absolute-convergence theorem of @carterleffen (#4069), retained
in @joaonevess's #143895. WPFiniteEulerCorrection computes the central change explicitly.
-/

open WeierstrassCurve NumberField IsDedekindDomain ArithmeticFunction Filter
open scoped Classical

namespace WPPrimeDeletion

/-- Cancel finitely many local denominators in a formal Euler product indexed by a Northcott norm. -/
theorem cancel_finite {ι : Type*} (q : ι → ℕ) [Northcott q] (S : Finset ι)
    (F G : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1)
    (hm : ∀ i ∈ S, F i * G i = 1) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) *
      (∏ i ∈ S, ofPowerSeries (q i) (G i)) =
    eulerProduct (fun i ↦ ofPowerSeries (q i) (if i ∈ S then 1 else F i)) := by
  classical
  let A (i : ι) := ofPowerSeries (q i) (F i)
  let B (i : ι) := ofPowerSeries (q i) (G i)
  let H (i : ι) : PowerSeries ℤ := if i ∈ S then 1 else F i
  have hH (i : ι) : (H i).constantCoeff = 1 := by by_cases hi : i ∈ S <;> simp [H, hi, hF]
  ext n
  obtain ⟨T, hST, ha, hh⟩ := ((eventually_ge_atTop S).and
    (((eventually_all_finset (Finset.range (n+1))).2 fun k _ ↦
      tendsTo_eulerProduct_ofPowerSeries q F hF k).and
      (tendsTo_eulerProduct_ofPowerSeries q H hH n))).exists
  have hB : (∏ i ∈ T, (if i ∈ S then B i else 1)) = ∏ i ∈ S, B i := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hST]
  have hfinite : (∏ i ∈ T, A i) * (∏ i ∈ S, B i) =
      ∏ i ∈ T, ofPowerSeries (q i) (H i) := by
    rw [← hB, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [A, B, H, hi, ← map_mul, hm i hi]
    · simp [H, hi, A]
  calc
    (eulerProduct A * (∏ i ∈ S, B i)) n = ((∏ i ∈ T, A i) * (∏ i ∈ S, B i)) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hi := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hij)
      exact congrArg (· * ((∏ i ∈ S, B i) ij.2)) (ha _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).symm
    _ = _ := by rw [hfinite]; exact hh

/-- A polynomial supported on the q-powers evaluates to P(q^(-s)) at every complex s. -/
theorem polynomial_hasSum (q : ℕ) (hq : 1 < q) (P : Polynomial ℤ) (s : ℂ) :
    LSeriesHasSum ((↑) ∘ ofPowerSeries q (P : PowerSeries ℤ)) s
      ((P.map (Int.castRingHom ℂ)).eval ((q : ℂ)^(-s))) := by
  let a : ℕ → ℂ := (↑) ∘ ofPowerSeries q (P : PowerSeries ℤ)
  have hi := Nat.pow_right_injective hq
  have hq0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hq)
  have term_pow (k : ℕ) : LSeries.term a s (q^k) =
      (P.coeff k : ℂ) * ((q : ℂ)^(-s))^k := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ hq0)]
    simp only [a, Function.comp_apply, ofPowerSeries_apply_pow hq, Polynomial.coeff_coe, Nat.cast_pow]
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have off (n : ℕ) (hn : n ∉ Set.range (q ^ ·)) : LSeries.term a s n = 0 := by
    by_cases h : n = 0
    · simp [h]
    rw [LSeries.term_of_ne_zero h]
    simp [a, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
  have finite_term (k : ℕ) (hk : k ∉ P.support) : LSeries.term a s (q^k) = 0 := by
    have hcoeff : P.coeff k = 0 := by simpa using hk
    rw [term_pow, hcoeff, Int.cast_zero, zero_mul]
  have ht : Summable (fun k ↦ LSeries.term a s (q^k)) := summable_of_ne_finset_zero finite_term
  have hsupp : Function.support (LSeries.term a s) ⊆ Set.range (q ^ ·) := fun n hn ↦
    not_not.1 fun hh ↦ hn (off n hh)
  refine LSeriesHasSum_iff.2 ⟨(hi.summable_iff off).mp ht, ?_⟩
  calc
    LSeries a s = ∑' k, LSeries.term a s (q^k) := (hi.tsum_eq hsupp).symm
    _ = ∑ k ∈ P.support, (P.coeff k : ℂ) * ((q : ℂ)^(-s))^k := by
      rw [tsum_eq_sum finite_term]
      exact Finset.sum_congr rfl fun k _ ↦ term_pow k
    _ = _ := by rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]; rfl

variable {K : Type*} [Field K] [NumberField K]

noncomputable def coefficients (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ArithmeticFunction ℤ := eulerProduct fun v : HeightOneSpectrum (𝓞 K) ↦
  ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (if v ∈ S then 1 else (E⁄(v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))

private noncomputable def localCoefficients (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    ArithmeticFunction ℤ :=
  ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (((E⁄(v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) : PowerSeries ℤ)

private theorem formal_product (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    E.LFunction * (∏ v ∈ S, localCoefficients E v) = coefficients E S := by
  haveI := BSDResearch.local_card_northcott (K := K)
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor localCoefficients coefficients
  apply cancel_finite
  · intro v
    simp [WeierstrassCurve.localPowerSeries]
  · intro v _
    apply PowerSeries.invOfUnit_mul
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp

private theorem local_hasSum (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    LSeriesHasSum ((↑) ∘ localCoefficients E v) s
      (WPFiniteEulerCorrection.localCorrection (v.adicCompletionIntegers K) (E⁄(v.adicCompletion K)) s) := by
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  apply polynomial_hasSum
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private theorem product_hasSum (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    LSeriesHasSum ((↑) ∘ (∏ v ∈ S, localCoefficients E v)) s (WPFiniteEulerCorrection.correction E S s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa [WPFiniteEulerCorrection.correction] using (polynomial_hasSum 2 (by decide) 1 s)
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    have h := ArithmeticFunction.LSeriesHasSum_mul
      (f := ((localCoefficients E v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
      (g := (((∏ i ∈ S, localCoefficients E i) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
      (local_hasSum E v s) ih
    rw [← ArithmeticFunction.intCoe_mul] at h
    simpa [WPFiniteEulerCorrection.correction, Finset.prod_insert, hv] using h

/-- The genuine Dirichlet series formed by suppressing precisely S has absolute sum
L(s) times its finite correction throughout the full half-plane of agreement. -/
theorem incomplete_hasSum (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : 3/2 < s.re) : LSeriesHasSum ((↑) ∘ coefficients E S) s
      (WPFiniteEulerCorrection.correction E S s * E.LSeries s) := by
  have hf := (BSDResearch.LSeriesSummable_of_three_halves_lt_re E hs).LSeriesHasSum
  have hh := ArithmeticFunction.LSeriesHasSum_mul
    (f := ((E.LFunction : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := (((∏ i ∈ S, localCoefficients E i) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    hf (product_hasSum E S s)
  rw [← ArithmeticFunction.intCoe_mul, formal_product] at hh
  simpa only [mul_comm] using hh

/-- Global meromorphic continuation of the complete L-series is equivalent to global
meromorphic continuation after deleting any finite set of places. -/
theorem continuation_iff (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) ↔
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re →
      L s = LSeries ((↑) ∘ coefficients E S) s) := by
  let C := WPFiniteEulerCorrection.correction E S
  have hm : Meromorphic C := fun s ↦ (WPFiniteEulerCorrection.analyticAt_correction E S s).meromorphicAt
  constructor
  · rintro ⟨L,hmer,hL⟩
    refine ⟨C * L, hm.mul hmer, fun s hs ↦ ?_⟩
    rw [Pi.mul_apply, hL s hs]
    exact (incomplete_hasSum E S hs).LSeries_eq.symm
  · rintro ⟨L,hmer,hL⟩
    refine ⟨L / C, hmer.div hm, fun s hs ↦ ?_⟩
    have hc : C s ≠ 0 := WPFiniteEulerCorrection.correction_ne_zero E S (by linarith)
    rw [Pi.div_apply, hL s hs, (incomplete_hasSum E S hs).LSeries_eq]
    change C s * E.LSeries s / C s = E.LSeries s
    field_simp

end WPPrimeDeletion

#print axioms WPPrimeDeletion.cancel_finite
#print axioms WPPrimeDeletion.polynomial_hasSum
#print axioms WPPrimeDeletion.incomplete_hasSum

#print axioms WPPrimeDeletion.continuation_iff
