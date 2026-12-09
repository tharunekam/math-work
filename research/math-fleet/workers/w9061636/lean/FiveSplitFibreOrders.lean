import FiveDedekindOverringPlaces
import FiveOverringPrimeExistence
import FiveFractionalBoundaryCorrection

open IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R S L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Field L]
    [Algebra R S] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] [IsFractionRing R L] [IsFractionRing S L]

/-- An element of the actual source-local normalization has
nonnegative order at every surviving target-normalization prime. -/
theorem overring_integral_principal_count_nonnegative
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal)
    (a : S) (nonzero : a ≠ 0) :
    0 ≤ FractionalIdeal.count L p
      (FractionalIdeal.spanSingleton R⁰ (algebraMap S L a)) := by
  have image_nonzero : algebraMap S L a ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero
  rw [overring_principal_count p q contraction _ image_nonzero,
    ← FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.count_coe_nonneg L q (Ideal.span {a})

/-- The actual integral source coordinates have no infinity
correction at a surviving global normalization prime. -/
theorem overring_regular_infinity_count
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal)
    (x y : S) (nonzero_x : x ≠ 0) (nonzero_y : y ≠ 0) :
    FractionalIdeal.count L p
      (infinityPullback (R := R) (algebraMap S L x) (algebraMap S L y)) = 0 := by
  have image_x : algebraMap S L x ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_x
  have image_y : algebraMap S L y ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_y
  rw [infinityPullback_count p _ _ image_x image_y,
    min_eq_left (overring_integral_principal_count_nonnegative
      (L := L) p q contraction x nonzero_x),
    min_eq_left (overring_integral_principal_count_nonnegative
      (L := L) p q contraction y nonzero_y)]
  norm_num

/-- The exact split ideal product in the local normalization gives
multiplicity one in the actual target normalization. -/
theorem split_pair_principal_count
    (p : HeightOneSpectrum R) (q₀ q₁ : HeightOneSpectrum S)
    (contraction : q₀.asIdeal.under R = p.asIdeal) (distinct : q₁ ≠ q₀)
    (a b : S) (nonzero_a : a ≠ 0) (nonzero_b : b ≠ 0)
    (split : Ideal.span {a} ⊔ Ideal.span {b} = q₀.asIdeal * q₁.asIdeal) :
    FractionalIdeal.count L p
      (FractionalIdeal.spanSingleton R⁰ (algebraMap S L a) +
        FractionalIdeal.spanSingleton R⁰ (algebraMap S L b)) = 1 := by
  have image_a : algebraMap S L a ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_a
  have image_b : algebraMap S L b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_b
  have prime₀_nonzero : (q₀.asIdeal : FractionalIdeal S⁰ L) ≠ 0 := by
    simpa only [FractionalIdeal.coeIdeal_eq_zero, Ideal.zero_eq_bot] using q₀.ne_bot
  have prime₁_nonzero : (q₁.asIdeal : FractionalIdeal S⁰ L) ≠ 0 := by
    simpa only [FractionalIdeal.coeIdeal_eq_zero, Ideal.zero_eq_bot] using q₁.ne_bot
  calc
    _ = min
        (FractionalIdeal.count L p
          (FractionalIdeal.spanSingleton R⁰ (algebraMap S L a)))
        (FractionalIdeal.count L p
          (FractionalIdeal.spanSingleton R⁰ (algebraMap S L b))) :=
      count_add p _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_a)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_b)
    _ = min
        (FractionalIdeal.count L q₀
          (FractionalIdeal.spanSingleton S⁰ (algebraMap S L a)))
        (FractionalIdeal.count L q₀
          (FractionalIdeal.spanSingleton S⁰ (algebraMap S L b))) := by
      rw [overring_principal_count p q₀ contraction _ image_a,
        overring_principal_count p q₀ contraction _ image_b]
    _ = FractionalIdeal.count L q₀
        (FractionalIdeal.spanSingleton S⁰ (algebraMap S L a) +
          FractionalIdeal.spanSingleton S⁰ (algebraMap S L b)) :=
      (count_add q₀ _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_a)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_b)).symm
    _ = 1 := by
      rw [← FractionalIdeal.coeIdeal_span_singleton,
        ← FractionalIdeal.coeIdeal_span_singleton,
        ← FractionalIdeal.coeIdeal_sup, split, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.count_mul L q₀ prime₀_nonzero prime₁_nonzero,
        FractionalIdeal.count_self, FractionalIdeal.count_maximal_coprime L q₀ distinct]
      norm_num

/-- The infinity correction vanishes at a split regular fibre, so the
full corrected point pullback has multiplicity one at each surviving
split prime. -/
theorem split_normalized_point_count
    (p : HeightOneSpectrum R) (q₀ q₁ : HeightOneSpectrum S)
    (contraction : q₀.asIdeal.under R = p.asIdeal) (distinct : q₁ ≠ q₀)
    (x y u v : S) (nonzero_x : x ≠ 0) (nonzero_y : y ≠ 0)
    (difference_x : x - u ≠ 0) (difference_y : y - v ≠ 0)
    (split : Ideal.span {x - u} ⊔ Ideal.span {y - v} = q₀.asIdeal * q₁.asIdeal) :
    FractionalIdeal.count L p
      (normalizedPointPullback (R := R)
        (algebraMap S L x) (algebraMap S L y)
        (algebraMap S L u) (algebraMap S L v)) = 1 := by
  let j := algebraMap S L
  have image_difference : j x - j u ≠ 0 := by
    rw [← map_sub]
    exact (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr difference_x
  have raw_count :
      FractionalIdeal.count L p
        (FractionalIdeal.spanSingleton R⁰ (j x - j u) +
          FractionalIdeal.spanSingleton R⁰ (j y - j v)) = 1 := by
    simpa only [map_sub] using
      split_pair_principal_count p q₀ q₁ contraction distinct
        (x - u) (y - v) difference_x difference_y split
  have infinity_count :
      FractionalIdeal.count L p (infinityPullback (R := R) (j x) (j y)) = 0 :=
    overring_regular_infinity_count p q₀ contraction x y nonzero_x nonzero_y
  have raw_nonzero :
      FractionalIdeal.spanSingleton R⁰ (j x - j u) +
        FractionalIdeal.spanSingleton R⁰ (j y - j v) ≠ (0 : FractionalIdeal R⁰ L) := by
    intro zero
    apply normalizedPointPullback_nonzero (R := R) (j x) (j y) (j u) (j v) image_difference
    simp [normalizedPointPullback, zero]
  change FractionalIdeal.count L p
    (normalizedPointPullback (R := R) (j x) (j y) (j u) (j v)) = 1
  rw [normalizedPointPullback,
    FractionalIdeal.count_mul L p raw_nonzero
      (pow_ne_zero 4 (infinityPullback_nonzero (R := R) (j x) (j y))),
    FractionalIdeal.count_pow, raw_count, infinity_count]
  norm_num

/-- Positive order of an integral principal ideal detects exactly
membership in the underlying height-one prime. -/
theorem positive_integral_principal_count_iff
    (q : HeightOneSpectrum S) (a : S) (nonzero : a ≠ 0) :
    0 < FractionalIdeal.count L q
        (FractionalIdeal.spanSingleton S⁰ (algebraMap S L a)) ↔ a ∈ q.asIdeal := by
  rw [← q.valuation_lt_one_iff_mem (K := L) a,
    adic_valuation_algebraMap_principal_count q a nonzero,
    ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

/-- Every positive point-generator order at a surviving global prime
is one of the two actual split normalization primes. -/
theorem positive_split_pair_prime
    (p : HeightOneSpectrum R) (q q₀ q₁ : HeightOneSpectrum S)
    (contraction : q.asIdeal.under R = p.asIdeal)
    (a b : S) (nonzero_a : a ≠ 0) (nonzero_b : b ≠ 0)
    (split : Ideal.span {a} ⊔ Ideal.span {b} = q₀.asIdeal * q₁.asIdeal)
    (positive : 0 < FractionalIdeal.count L p
      (FractionalIdeal.spanSingleton R⁰ (algebraMap S L a) +
        FractionalIdeal.spanSingleton R⁰ (algebraMap S L b))) :
    q = q₀ ∨ q = q₁ := by
  have image_a : algebraMap S L a ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_a
  have image_b : algebraMap S L b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := S) (K := L)).not.mpr nonzero_b
  rw [count_add p _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_a)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr image_b),
    overring_principal_count p q contraction _ image_a,
    overring_principal_count p q contraction _ image_b] at positive
  have member_a : a ∈ q.asIdeal :=
    (positive_integral_principal_count_iff (L := L) q a nonzero_a).mp
      (lt_of_lt_of_le positive (min_le_left _ _))
  have member_b : b ∈ q.asIdeal :=
    (positive_integral_principal_count_iff (L := L) q b nonzero_b).mp
      (lt_of_lt_of_le positive (min_le_right _ _))
  have contains : q₀.asIdeal * q₁.asIdeal ≤ q.asIdeal := by
    rw [← split]
    exact sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr member_a)
      ((Ideal.span_singleton_le_iff_mem _).mpr member_b)
  rcases q.isPrime.mul_le.mp contains with first | second
  · left
    apply HeightOneSpectrum.ext
    exact (q₀.isMaximal.eq_of_le q.isPrime.ne_top first).symm
  · right
    apply HeightOneSpectrum.ext
    exact (q₁.isMaximal.eq_of_le q.isPrime.ne_top second).symm

/-- The actual local residue construction and split product exhaust
positive support at every global place where the overring is regular. -/
theorem positive_split_pair_support
    (p : HeightOneSpectrum R) (q₀ q₁ : HeightOneSpectrum S)
    (regular : ∀ s : S, algebraMap S L s ∈
      HeightOneSpectrum.valuationSubringAtPrime L p)
    (a b : S) (nonzero_a : a ≠ 0) (nonzero_b : b ≠ 0)
    (split : Ideal.span {a} ⊔ Ideal.span {b} = q₀.asIdeal * q₁.asIdeal)
    (positive : 0 < FractionalIdeal.count L p
      (FractionalIdeal.spanSingleton R⁰ (algebraMap S L a) +
        FractionalIdeal.spanSingleton R⁰ (algebraMap S L b))) :
    p.asIdeal = q₀.asIdeal.under R ∨ p.asIdeal = q₁.asIdeal.under R := by
  obtain ⟨q, contraction⟩ := overring_prime_exists_of_regular p regular
  rcases positive_split_pair_prime p q q₀ q₁ contraction
    a b nonzero_a nonzero_b split positive with first | second
  · exact Or.inl (by simpa only [first] using contraction.symm)
  · exact Or.inr (by simpa only [second] using contraction.symm)

#print axioms overring_integral_principal_count_nonnegative
#print axioms overring_regular_infinity_count
#print axioms split_pair_principal_count
#print axioms split_normalized_point_count
#print axioms positive_integral_principal_count_iff
#print axioms positive_split_pair_prime
#print axioms positive_split_pair_support

end
end BealCM.FiveFibre.ProjectiveCorrespondence
