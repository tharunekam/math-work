namespace ProfiniteDomain.FiniteConstants

open scoped nonZeroDivisors TensorProduct

/-- The algebraic constants over a number field are themselves a number field. -/
theorem numberField_algebraicClosure
    (k K : Type*) [Field k] [NumberField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : NumberField (algebraicClosure k K) := by
  letI := moduleFinite_algebraicClosure k K
  exact NumberField.of_module_finite k (algebraicClosure k K)

/-- This applies directly to the fraction field of a finite-type integer domain;
the integer domain need not already contain its algebraic constants. -/
theorem numberField_constants_of_finiteType_int
    (A K : Type*) [CommRing A] [IsDomain A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] [Algebra.FiniteType ℤ A] :
    NumberField (algebraicClosure ℚ K) := by
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ A K
  letI : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  exact numberField_algebraicClosure ℚ K

/-- After adjoining all algebraic constants over a perfect base, the function field
remains a domain upon extension to the algebraic closure of those constants. -/
theorem isDomain_tensor_algebraicClosure_over_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    IsDomain (K ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  letI : PerfectField E := Algebra.IsAlgebraic.perfectField k
  letI : IsSepClosure E (AlgebraicClosure E) :=
    ⟨IsSepClosed.of_isAlgClosed (AlgebraicClosure E), inferInstance⟩
  have hsc : separableClosure E K = ⊥ := separableClosure_over_constants_eq_bot k K
  letI : IsDomain (K ⊗[E] SeparableClosure E) :=
    geomIrred_tensor_sep_isDomain E K hsc
  let e : AlgebraicClosure E ≃ₐ[E] SeparableClosure E :=
    IsSepClosure.equiv E (AlgebraicClosure E) (SeparableClosure E)
  let t : (K ⊗[E] AlgebraicClosure E) ≃ₐ[E] (K ⊗[E] SeparableClosure E) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) e
  exact t.toMulEquiv.isDomain (K ⊗[E] SeparableClosure E)

/-- The same algebraic-closure domain property descends to every algebra over the
constant field which injects into the function field. -/
theorem isDomain_tensor_algebraicClosure_of_injective_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra (algebraicClosure k K) A]
    (ι : A →ₐ[algebraicClosure k K] K) (hι : Function.Injective ι) :
    IsDomain (A ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) :=
    isDomain_tensor_algebraicClosure_over_constants k K
  let eK : (Ω ⊗[E] K) ≃ₐ[E] (K ⊗[E] Ω) := Algebra.TensorProduct.comm E Ω K
  letI : IsDomain (Ω ⊗[E] K) := eK.toMulEquiv.isDomain (K ⊗[E] Ω)
  let φ : (Ω ⊗[E] A) →ₐ[Ω] (Ω ⊗[E] K) :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) ι
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (R := E) (M := Ω) ι.toLinearMap hι
  letI : IsDomain (Ω ⊗[E] A) := Function.Injective.isDomain φ.toRingHom hφ
  exact (Algebra.TensorProduct.comm E A Ω).toMulEquiv.isDomain (Ω ⊗[E] A)

end ProfiniteDomain.FiniteConstants
