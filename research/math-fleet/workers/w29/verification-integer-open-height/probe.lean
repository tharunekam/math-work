import OMAStatements.S_mo_361229

namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective


end ProfiniteDomain.Arithmetic


namespace ProfiniteDomain.Spreading

/-- Every nonzero prime of a one-dimensional affine characteristic-zero integer
domain is maximal with finite residue. Thus the rational generic fiber is a field. -/
theorem isField_integer_generic_of_dimension_one (A B : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A]
    [CommRing B] [Nontrivial B] [Algebra A B] [Algebra ℚ B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] : IsField B := by
  classical
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := B)
  letI : M.IsMaximal := hM
  let P := M.under A
  have hP : P.IsPrime := Ideal.comap_isPrime (algebraMap A B) M
  have hz : P = ⊥ := by
    by_contra hne
    letI : P.IsMaximal := hP.isMaximal_of_ne_bot hne
    letI : Finite (A ⧸ P) := ProfiniteDomain.Arithmetic.finite_closed_residue A ⟨P, inferInstance⟩
    letI := Ideal.Quotient.field M
    letI : CharZero (B ⧸ M) := charZero_of_injective_ringHom (algebraMap ℚ (B ⧸ M)).injective
    let f : A →+* B ⧸ M := (Ideal.Quotient.mk M).comp (algebraMap A B)
    let g : A ⧸ P →+* B ⧸ M := Ideal.Quotient.lift P f (fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have hinj : Function.Injective (fun n : ℕ => (n : A ⧸ P)) := by
      intro m n h
      exact Nat.cast_injective (R := B ⧸ M) (by simpa only [map_natCast] using congrArg g h)
    letI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  have ht : M = ⊥ := by
    rw [← IsLocalization.map_under (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B M]
    change Ideal.map _ P = ⊥
    rw [hz, Ideal.map_bot]
  exact Ring.isField_iff_maximal_bot.mpr (ht ▸ hM)

private theorem finite_rat_module_of_finite (E : Type*) [AddCommGroup E]
    {m n : Module ℚ E} (h : @Module.Finite ℚ E _ _ m) : @Module.Finite ℚ E _ _ n :=
  (Subsingleton.elim m n) ▸ h

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Each characteristic-zero, dimension-at-most-one affine integer domain has a number
field as fraction field. This applies separately to the horizontal components. -/
theorem fraction_numberField_of_dimension_one (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] : NumberField (FractionRing A) := by
  classical
  let B := ℚ ⊗[ℤ] A
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have hm : M ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hm
  have hb := isField_integer_generic_of_dimension_one A B
  letI := hb.toField
  letI : IsFractionRing A B := IsLocalization.of_le M (nonZeroDivisors A) hm fun a ha =>
    isUnit_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp ha)
      ((IsLocalization.injective B hm) (h.trans (map_zero _).symm)))
  have hf := finite_of_finite_type_of_isJacobsonRing ℚ B
  letI : CharZero B := charZero_of_injective_ringHom (algebraMap ℚ B).injective
  letI : NumberField B := {
    to_charZero := inferInstance
    to_finiteDimensional := finite_rat_module_of_finite B hf }
  exact NumberField.of_ringEquiv B (FractionRing A) (FractionRing.algEquiv A B).symm.toRingEquiv

end ProfiniteDomain.Spreading

#print axioms ProfiniteDomain.Spreading.isField_integer_generic_of_dimension_one
#print axioms ProfiniteDomain.Spreading.fraction_numberField_of_dimension_one
