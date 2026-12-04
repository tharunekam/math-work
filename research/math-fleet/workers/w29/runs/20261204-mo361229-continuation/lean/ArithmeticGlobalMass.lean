module

public import ArithmeticFiberQuotients
public import ClosedPointFiberMass
public import MassEstimates

@[expose] public section

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

noncomputable def primeFiberMass (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) : ℝ :=
  ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
    pointWeight (coefficientQuotientRing K A p) d t M

theorem primeFiberMass_eq_fiber (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) :
    primeFiberMass K A d t p =
      ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 := by
  let e := coefficientQuotientEquiv K A p
  unfold primeFiberMass
  calc
    _ = ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
        pointWeight A d t (e M).1 := by
      apply tsum_congr
      intro M
      simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]
    _ = _ := e.tsum_eq (fun m => pointWeight A d t m.1)

theorem coefficient_fiber_summable (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K))
    (hs : Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
      pointWeight (coefficientQuotientRing K A p) d t M)) :
    Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1) := by
  let e := coefficientQuotientEquiv K A p
  apply e.summable_iff.mp
  exact hs.congr fun M => by
    simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]

/-- The convergent global closed-point sum is the sum of the actual finite-field
fiber sums. Neither reindexing nor convergence is hidden in a formal Euler product. -/
theorem sum_by_coefficient_primes (d : ℕ) (t : ℝ)
    (hf : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
        pointWeight (coefficientQuotientRing K A p) d t M))
    (hp : Summable (primeFiberMass K A d t)) :
    Summable (pointWeight A d t) ∧
      (∑' m : MaximalSpectrum A, pointWeight A d t m) =
        ∑' p : HeightOneSpectrum (RingOfIntegers K), primeFiberMass K A d t p := by
  classical
  have hs : Summable (pointWeight A d t) := by
    apply (summable_partition (f := pointWeight A d t)
      (s := fun p : HeightOneSpectrum (RingOfIntegers K) =>
        {m : MaximalSpectrum A | coefficientPrime K A m = p})
      (fun m : MaximalSpectrum A =>
        show 0 ≤ pointWeight A d t m from
          Real.rpow_nonneg (Nat.cast_nonneg (Nat.card (A ⧸ m.1))) _) ?_).2
    · refine ⟨?_, ?_⟩
      · intro p
        change Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1)
        exact coefficient_fiber_summable K A d t p (hf p)
      · change Summable (fun p : HeightOneSpectrum (RingOfIntegers K) =>
          ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1)
        simpa only [← primeFiberMass_eq_fiber K A d t] using hp
    · intro m
      exact ⟨coefficientPrime K A m, rfl, fun p h => h.symm⟩
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' p : HeightOneSpectrum (RingOfIntegers K),
        ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 :=
      (hs.hasSum.tsum_fiberwise (coefficientPrime K A)).tsum_eq.symm
    _ = _ := tsum_congr fun p => (primeFiberMass_eq_fiber K A d t p).symm

theorem prime_fiber_estimate (d M : ℕ) (C t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) (hC : 0 ≤ C) (ht : 0 < t)
    (pointBound : ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F]
      [Finite F], Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
        M * Nat.card F ^ d)
    (firstDegreeError :
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Summable (fun m : MaximalSpectrum (coefficientQuotientRing K A p) =>
      pointWeight (coefficientQuotientRing K A p) d t m) ∧
      |primeFiberMass K A d t p - primeWeight K t p| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI := Ideal.Quotient.field p.asIdeal
  letI : Finite (RingOfIntegers K ⧸ p.asIdeal) := inferInstance
  letI : Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal)
      (coefficientQuotientRing K A p) := coefficientQuotientRing_finiteType K A p
  have h := ClosedPointFiberMass.actual_fiber_mass_error
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)
    d M C t hC ht pointBound firstDegreeError
  simpa only [pointWeight, primeFiberMass, primeWeight, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, add_comm t 1] using h

/-- Uniform geometric estimates outside a finite set of empty coefficient fibers
give logarithmic mass one for the actual arithmetic closed points. -/
theorem actual_mass_order_one (d M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (bad : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (emptyBad : ∀ p ∈ bad, IsEmpty (MaximalSpectrum (coefficientQuotientRing K A p)))
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          M * Nat.card F ^ d)
    (firstDegreeError : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  let base (p : HeightOneSpectrum (RingOfIntegers K)) :=
    C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
      2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)
  let b (p : HeightOneSpectrum (RingOfIntegers K)) :=
    base p + if p ∈ bad then (1 : ℝ) else 0
  have hbase (p : HeightOneSpectrum (RingOfIntegers K)) : 0 ≤ base p := by
    exact add_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hb : Summable b := by
    apply (MassEstimates.summable_arithmetic_error K C (M : ℝ)).add
    apply summable_of_hasFiniteSupport
    apply bad.finite_toSet.subset
    intro p hp
    change (if p ∈ bad then (1 : ℝ) else 0) ≠ 0 at hp
    by_contra hn
    exact hp (if_neg hn)
  have hz (t : ℝ) (p : HeightOneSpectrum (RingOfIntegers K)) (hp : p ∈ bad) :
      primeFiberMass K A d t p = 0 := by
    letI := emptyBad p hp
    simp [primeFiberMass]
  have herror (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (RingOfIntegers K)) :
      |primeFiberMass K A d t p - primeWeight K t p| ≤ b p := by
    by_cases hp : p ∈ bad
    · rw [hz t p hp, zero_sub, abs_neg, abs_of_nonneg (primeWeight_small K t ht p).1]
      simp only [b, if_pos hp]
      linarith [(primeWeight_small K t ht p).2, hbase p]
    · simpa only [b, if_neg hp, add_zero, base] using
        (prime_fiber_estimate K A d M C t p hC ht
          (pointBound p hp) (firstDegreeError p hp)).2
  have houter (t : ℝ) (ht : 0 < t) : Summable (primeFiberMass K A d t) := by
    have hd : Summable (fun p : HeightOneSpectrum (RingOfIntegers K) =>
        primeFiberMass K A d t p - primeWeight K t p) := by
      apply Summable.of_norm
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => by simpa only [Real.norm_eq_abs] using herror t ht p) hb
    exact (hd.add (primeWeight_summable K t ht)).congr
      (fun p => sub_add_cancel (primeFiberMass K A d t p) (primeWeight K t p))
  have hfibers (t : ℝ) (ht : 0 < t)
      (p : HeightOneSpectrum (RingOfIntegers K)) :
      Summable (fun m : MaximalSpectrum (coefficientQuotientRing K A p) =>
        pointWeight (coefficientQuotientRing K A p) d t m) := by
    by_cases hp : p ∈ bad
    · letI := emptyBad p hp
      exact Summable.of_finite
    · exact (prime_fiber_estimate K A d M C t p hC ht
        (pointBound p hp) (firstDegreeError p hp)).1
  have hlimit := MassEstimates.tendsto_normalized_tsum_of_summable_error
    (primeFiberMass K A d) (primeWeight K) b 1 hb (primeWeight_summable K)
    herror (primeIdeal_mass_order_one K)
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(sum_by_coefficient_primes K A d t (hfibers t ht) (houter t ht)).2]

end ProfiniteDomain.ArithmeticGlobalMass
