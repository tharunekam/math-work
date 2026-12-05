import ConstantFieldTensorDomain
import PrimitiveBertiniIncidence

namespace ProfiniteDomain.FiniteConstants

open scoped TensorProduct nonZeroDivisors

/-- Over the full field of algebraic constants of a perfect field, a function
field is geometrically irreducible and geometrically reduced. -/
theorem geometrically_integral_over_full_constants (F K : Type) [Field F] [PerfectField F]
    [Field K] [Algebra F K] :
    Algebra.IsGeometricallyIrreducible (algebraicClosure F K) K ∧
      Algebra.IsGeometricallyReduced (algebraicClosure F K) K := by
  let E := algebraicClosure F K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) := isDomain_tensor_algebraicClosure_over_constants F K
  have hi : IrreducibleSpace (PrimeSpectrum (K ⊗[E] Ω)) := inferInstance
  have hg : Algebra.IsGeometricallyIrreducible E K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae E K (SeparableClosure E) Ω).out 3 4).mp hi
  letI : IsDomain (Ω ⊗[E] K) :=
    (Algebra.TensorProduct.comm E Ω K).toMulEquiv.isDomain (K ⊗[E] Ω)
  exact ⟨hg, (Algebra.isGeometricallyReduced_field_iff E K).mpr inferInstance⟩

/-- For an arithmetic source of positive relative dimension, the actual full
algebraic constant field supplies all four field-theoretic inputs to generic-line
Bertini. The source ring need not contain its constants. -/
theorem arithmetic_constant_field_bertini_inputs (A K : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    (hn : ¬ NumberField K) :
    let k := algebraicClosure ℚ K
    NumberField k ∧ Algebra.EssFiniteType k K ∧ Algebra.IsGeometricallyIrreducible k K ∧
      Algebra.IsGeometricallyReduced k K ∧ ∃ z : K, Transcendental k z := by
  let k := algebraicClosure ℚ K
  letI : NumberField k := numberField_constants_of_finiteType_int A K
  letI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ A K
  letI : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp ℚ k K
  obtain ⟨hir, hred⟩ := geometrically_integral_over_full_constants ℚ K
  refine ⟨inferInstance, inferInstance, hir, hred, ?_⟩
  by_contra h
  letI : Algebra.IsAlgebraic k K :=
    ⟨fun x => Classical.byContradiction fun hx => h ⟨x, hx⟩⟩
  letI : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact hn (NumberField.of_module_finite k K)

end ProfiniteDomain.FiniteConstants

namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

/-- The actual fraction field of a finite-type integer domain which is not a
number field has a primitive monic coordinate presentation and an absolutely
irreducible generic plane section over its own algebraic number field of constants. -/
theorem exists_arithmetic_primitive_model_with_generic_plane (A K : Type)
    [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] (hn : ¬ NumberField K) :
    let k := algebraicClosure ℚ K
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  let k := algebraicClosure ℚ K
  obtain ⟨hnum, hft, hgi, _, z, hz⟩ := FiniteConstants.arithmetic_constant_field_bertini_inputs A K hn
  letI : NumberField k := hnum
  letI : Algebra.EssFiniteType k K := hft
  letI : Algebra.IsGeometricallyIrreducible k K := hgi
  exact exists_primitive_model_with_generic_plane k K hz

end ProfiniteDomain.PointBounds
