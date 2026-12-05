import CommonIntegerOpen

namespace ProfiniteDomain.Spreading

/-- In a subring whose fraction field is a number field, inverting the nonzero
integers already gives the entire fraction field. -/
theorem numberField_fraction_isIntegerGeneric (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [NumberField K] [Algebra A K] [IsFractionRing A K] :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) K := by
  letI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  letI : Algebra.IsAlgebraic ℤ K := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ⟩
  letI : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.of_injective
    (algebraMap A K).toIntAlgHom (IsFractionRing.injective A K)
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    change IsUnit (algebraMap A K (n : A))
    rw [map_intCast, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
  · intro x
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors A) x
    obtain ⟨n, hn, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (b : A)).exists_nonzero_dvd b.property
    let d : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) :=
      ⟨algebraMap ℤ A n, ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩⟩
    refine ⟨⟨a * c, d⟩, ?_⟩
    change x * algebraMap A K (algebraMap ℤ A n) = algebraMap A K (a * c)
    rw [hc, map_mul, ← mul_assoc, hb, map_mul]
  · intro a b h
    obtain rfl := (IsFractionRing.injective A K) h
    exact ⟨1, rfl⟩

/-- A finite-type subring of a number field with that fraction field agrees with its
ring of integers after a single nonzero rational integer is inverted. -/
theorem exists_numberRing_integer_open (A K : Type*) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [NumberField K] [Algebra A K] [IsFractionRing A K] :
    ∃ n : ℤ, n ≠ 0 ∧ Nonempty (Localization.Away (n : A) ≃+*
      Localization.Away (n : NumberField.RingOfIntegers K)) := by
  letI := numberField_fraction_isIntegerGeneric A K
  exact exists_common_integer_open A K (NumberField.RingOfIntegers K)
    (IsFractionRing.injective A K) (IsFractionRing.injective (NumberField.RingOfIntegers K) K)

end ProfiniteDomain.Spreading
