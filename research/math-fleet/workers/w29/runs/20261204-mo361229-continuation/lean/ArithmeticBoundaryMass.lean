module

public import ArithmeticGlobalMass
public import LowerDimensionalMass

@[expose] public section

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

/-- A finite set of exceptions to a real estimate can be absorbed by enlarging
its coefficient, provided the comparison function is strictly positive there. -/
private theorem absorb_finite_exceptions {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 < g i) (h : ∀ i ∉ s, f i ≤ C * g i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, f i ≤ D * g i := by
  classical
  let E := ∑ j ∈ s, f j / g j
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => div_nonneg (hf j) (hg j).le
  refine ⟨C + E, add_nonneg hC hE, fun i => ?_⟩
  by_cases hi : i ∈ s
  · have hb : f i / g i ≤ E :=
      Finset.single_le_sum (f := fun j => f j / g j) (fun j _ => div_nonneg (hf j) (hg j).le) hi
    exact (div_le_iff₀ (hg i)).mp (le_trans hb (by linarith))
  · exact (h i hi).trans (mul_le_mul_of_nonneg_right (by linarith) (hg i).le)

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- Restriction embeds the points of each coefficient fiber into the ordinary
finite-field points of the entire arithmetic algebra. Thus a point bound from
integer-open normalization works uniformly at every coefficient prime. -/
theorem coefficient_points_le_ambient (p : HeightOneSpectrum (RingOfIntegers K))
    (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F] :
    Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
      Nat.card (A →+* F) := by
  let I := p.asIdeal.map (algebraMap (RingOfIntegers K) A)
  let restrict (f : coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) :
      A →+* F := f.toRingHom.comp (Ideal.Quotient.mk I)
  letI : Finite (A →+* F) := Decomposition.finite_homs_to_finite A F
  apply Nat.card_le_card_of_injective restrict
  intro f g h
  have heq : f.toRingHom = g.toRingHom :=
    (RingHom.cancel_right (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp h
  exact AlgHom.ext fun x => DFunLike.congr_fun heq x

/-- The exceptional coefficient fibers may be nonempty. Each needs only its own
polynomial upper bound over finite extensions of its residue field. -/
theorem actual_mass_order_one_finite_exceptions (d M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (bad : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (B : HeightOneSpectrum (RingOfIntegers K) → ℕ)
    (outsideBound : ∀ p ∉ bad, B p ≤ M)
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          B p * Nat.card F ^ d)
    (firstDegreeError : ∀ p : HeightOneSpectrum (RingOfIntegers K), p ∉ bad →
      |(Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (RingOfIntegers K ⧸ p.asIdeal)) : ℝ) /
          (Ideal.absNorm p.asIdeal : ℝ) ^ d - 1| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  obtain ⟨D, hD, herr⟩ := absorb_finite_exceptions bad _ _ C hC
    (fun _ => abs_nonneg _) (fun p => Real.rpow_pos_of_pos
      (show 0 < (Ideal.absNorm p.asIdeal : ℝ) by
        exact_mod_cast Nat.pos_of_ne_zero (fun hz => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz))) _) firstDegreeError
  apply actual_mass_order_one K A d (M + bad.sup B) D hD ∅
  · simp
  · intro p _ F _ _ _
    apply (pointBound p F).trans
    apply Nat.mul_le_mul_right
    by_cases hp : p ∈ bad
    · exact (Finset.le_sup hp).trans (Nat.le_add_left _ _)
    · exact (outsideBound p hp).trans (Nat.le_add_right _ _)
  · exact fun p _ => herr p

/-- A relative-dimension-`d` point-growth bound makes the entire arithmetic
closed-point mass negligible at exponent `d + 2 + t`. This controls closed
boundaries of codimension at least one in the leading term. -/
theorem lower_dimensional_mass_order_zero (d M : ℕ)
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          M * Nat.card F ^ d) :
    (∀ t > 0, Summable (pointWeight A d (1 + t))) ∧
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d (1 + t) m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  let b (p : HeightOneSpectrum (RingOfIntegers K)) :=
    2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)
  have hb : Summable b := (primeSquareMajorant_summable K).mul_left (2 * (M : ℝ))
  have hf (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (RingOfIntegers K)) :
      Summable (fun m => pointWeight (coefficientQuotientRing K A p) d (1 + t) m) ∧
      0 ≤ primeFiberMass K A d (1 + t) p ∧ primeFiberMass K A d (1 + t) p ≤ b p := by
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Finite (RingOfIntegers K ⧸ p.asIdeal) := inferInstance
    letI : Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) := coefficientQuotientRing_finiteType K A p
    simpa only [pointWeight, primeFiberMass, b, Ideal.absNorm_apply, Submodule.cardQuot_apply] using
      LowerDimensionalMass.actual_fiber_mass_bound (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) d M t ht (pointBound p)
  have hg (t : ℝ) (ht : 0 < t) := sum_by_coefficient_primes K A d (1 + t)
    (fun p => (hf t ht p).1)
    (Summable.of_nonneg_of_le (fun p => (hf t ht p).2.1) (fun p => (hf t ht p).2.2) hb)
  refine ⟨fun t ht => (hg t ht).1, ?_⟩
  have hz := MassEstimates.tendsto_normalized_tsum_of_summable_error
    (fun t p => primeFiberMass K A d (1 + t) p) (fun _ _ => 0) b 0 hb
    (fun _ _ => summable_zero) (fun t ht p => by
      simpa only [sub_zero, abs_of_nonneg (hf t ht p).2.1] using (hf t ht p).2.2)
    (by simpa only [tsum_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)))
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(hg t ht).2]

end ProfiniteDomain.ArithmeticGlobalMass
