import ArithmeticBoundaryMass
import MonicModelAlgebra
import LocalizedMonicPoints

namespace ProfiniteDomain.LowerDimensionalMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

/-- Polynomial growth of extension-field point counts bounds the whole residue
fiber by the first power of its normalized prime weight. -/
theorem fiber_mass_bound_at_leading_dimension (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (t : ℝ) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) ∧
    0 ≤ (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) ∧
    (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) ≤
        2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-(1 + t)) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + t))
  let y := q ^ (-((d : ℝ) + 1 + t))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  obtain ⟨hs, hs0, hsbound⟩ := positive_geometric_bound x (M : ℝ) hx hxhalf
    (Nat.cast_nonneg M) a (coefficient_bounds k A d M pointBound) (coefficient_zero k A d)
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n t
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t)) =
        y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + t)) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_, ?_⟩
  · rw [hsum']
    exact hs0
  · rw [hsum']
    exact hsbound

end ProfiniteDomain.LowerDimensionalMass

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain PrimeIdealMass ArithmeticCoefficientFibers PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A uniform polynomial upper bound on all field-valued points gives honest
convergence of the global arithmetic series at every exponent above d+1. -/
theorem summable_of_coefficient_point_bound (K A : Type) [Field K] [NumberField K]
    [CommRing A] [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A] (d M : ℕ)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d) (t : ℝ) (ht : 0 < t) :
    Summable (pointWeight A d t) := by
  let O := RingOfIntegers K
  have hu (p : HeightOneSpectrum O) (F : Type) [Field F] [Algebra (O ⧸ p.asIdeal) F]
      [Finite F] : Nat.card (coefficientQuotientRing K A p →ₐ[O ⧸ p.asIdeal] F) ≤
        M * Nat.card F ^ d := by
    let k := O ⧸ p.asIdeal
    letI : Algebra O F := ((algebraMap k F).comp (Ideal.Quotient.mk p.asIdeal)).toAlgebra
    letI : IsScalarTower O k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Nat.card_congr (coefficient_fiber_points_equiv O A F p.asIdeal)).le.trans (upper F)
  have hf (p : HeightOneSpectrum O) :
      Summable (fun m => pointWeight (coefficientQuotientRing K A p) d t m) ∧
      0 ≤ primeFiberMass K A d t p ∧ primeFiberMass K A d t p ≤ 2 * M * primeWeight K t p := by
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Finite (O ⧸ p.asIdeal) := inferInstance
    letI : Algebra.FiniteType (O ⧸ p.asIdeal) (coefficientQuotientRing K A p) :=
      coefficientQuotientRing_finiteType K A p
    simpa only [pointWeight, primeFiberMass, primeWeight, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      add_comm t 1] using LowerDimensionalMass.fiber_mass_bound_at_leading_dimension
        (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p) d M t ht (hu p)
  exact (sum_by_coefficient_primes K A d t (fun p => (hf p).1)
    (Summable.of_nonneg_of_le (fun p => (hf p).2.1) (fun p => (hf p).2.2)
      ((primeWeight_summable K t ht).mul_left (2 * (M : ℝ))))).1

/-- The localized monic model has an absolutely convergent closed-point series
for every positive real shift, including at bad coefficient primes. -/
theorem localized_monic_model_summable (K : Type) [Field K] [NumberField K] (s : ℤ)
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K))))
    (hQ : Q.Monic) (t : ℝ) (ht : 0 < t) : Summable (pointWeight (AdjoinRoot Q) d t) := by
  letI : @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) :=
    number_ring_monic_adjoinRoot_int_finiteType K s d Q hQ
  letI : Algebra (RingOfIntegers K) (AdjoinRoot Q) :=
    PointBounds.localized_monic_coefficient_algebra (RingOfIntegers K) (s : RingOfIntegers K) Q
  exact summable_of_coefficient_point_bound K (AdjoinRoot Q) d Q.natDegree
    (fun F _ _ _ => monic_localized_model_points_le (RingOfIntegers K) F (s : RingOfIntegers K) d Q hQ) t ht

end ProfiniteDomain.ArithmeticGlobalMass
