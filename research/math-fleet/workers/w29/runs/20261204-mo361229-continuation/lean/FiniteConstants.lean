namespace ProfiniteDomain.FiniteConstants

open scoped nonZeroDivisors

/-- Over a perfect field, algebraic constants are exactly separable constants. -/
theorem algebraicClosure_eq_separableClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    algebraicClosure k K = separableClosure k K := by
  ext x
  simp only [mem_algebraicClosure_iff', mem_separableClosure_iff]
  exact ⟨fun hx => PerfectField.separable_of_irreducible (minpoly.irreducible hx),
    IsSeparable.isIntegral⟩

/-- The algebraic constants of a finitely generated function field form a finite extension. -/
theorem moduleFinite_algebraicClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Module.Finite k (algebraicClosure k K) := by
  rw [algebraicClosure_eq_separableClosure]
  exact part2 k K (IntermediateField.fg_top k K)

/-- Over a finite base field, the constant field is finite as a type. -/
theorem finite_algebraicClosure
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Finite (algebraicClosure k K) := by
  classical
  letI := moduleFinite_algebraicClosure k K
  let b := Module.finBasis k (algebraicClosure k K)
  exact Finite.of_injective b.equivFun b.equivFun.injective

theorem algebraicClosure_card_eq_pow
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    Nat.card (algebraicClosure k K) =
      Nat.card k ^ Module.finrank k (algebraicClosure k K) := by
  letI := moduleFinite_algebraicClosure k K
  exact Module.natCard_eq_pow_finrank

/-- No new separable constants remain after extending the base to the full constant field. -/
theorem separableClosure_over_constants_eq_bot
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    separableClosure (algebraicClosure k K) K = ⊥ := by
  apply bot_unique
  intro x hx
  rw [← algebraicClosure.algebraicClosure_eq_bot k K]
  exact (mem_separableClosure_iff.mp hx).isIntegral

/-- Constant-field finiteness for the fraction field of an actual finite-type domain. -/
theorem fractionRing_constants_finite
    (k A K : Type*) [Field k] [Finite k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    Module.Finite k (algebraicClosure k K) ∧ Finite (algebraicClosure k K) := by
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  exact ⟨moduleFinite_algebraicClosure k K, finite_algebraicClosure k K⟩

end ProfiniteDomain.FiniteConstants
