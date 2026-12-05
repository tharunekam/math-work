import FiniteResidueFields
import CommonIntegerOpen

namespace ProfiniteDomain.Spreading

/-- The contraction of a rational generic-fiber prime cannot be a closed point of
an affine integer scheme, since every closed point has finite residue field. -/
theorem not_isMaximal_under_rational_prime (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Algebra A T] [Algebra ℚ T] (P : Ideal T) [P.IsPrime] :
    ¬ (P.under A).IsMaximal := by
  intro hm
  letI : (P.under A).IsMaximal := hm
  letI : Finite (A ⧸ P.under A) :=
    ProfiniteDomain.Arithmetic.finite_closed_residue A ⟨_,hm⟩
  letI : CharZero (T ⧸ P) := charZero_of_injective_ringHom (algebraMap ℚ (T ⧸ P)).injective
  let f : A →+* T ⧸ P := (Ideal.Quotient.mk P).comp (algebraMap A T)
  let g : A ⧸ P.under A →+* T ⧸ P := Ideal.Quotient.lift _ f fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hinj : Function.Injective (fun n : ℕ => (n : A ⧸ P.under A)) := by
    intro m n h
    exact Nat.cast_injective (R := T ⧸ P) (by simpa only [map_natCast] using congrArg g h)
  letI : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The entire rational generic algebra of an affine integer ring of dimension at
most one has dimension zero. No irreducibility assumption on the ring is required. -/
theorem integer_generic_krullDimLE_zero (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] [Algebra A T] [Algebra ℚ T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T] :
    Ring.KrullDimLE 0 T := by
  apply Ring.KrullDimLE.mk₀
  intro P hP
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_le_maximal P hP.ne_top
  letI : Q.IsMaximal := hQ
  letI : P.IsPrime := hP
  have hmin := (Ring.krullDimLE_one_iff.mp (inferInstance : Ring.KrullDimLE 1 A)
    (Q.under A) (Ideal.comap_isPrime (algebraMap A T) Q)).resolve_right
      (not_isMaximal_under_rational_prime A T Q)
  rw [minimalPrimes_eq_minimals] at hmin
  have hc : P.under A = Q.under A := le_antisymm (Ideal.comap_mono hPQ)
    (hmin.2 (Ideal.comap_isPrime (algebraMap A T) P) (Ideal.comap_mono hPQ))
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have he : P = Q := by
    rw [← IsLocalization.map_under M T P, hc, IsLocalization.map_under M T Q]
  exact he ▸ hQ

/-- The characteristic-zero generic algebra is finite-dimensional on every
dimension-one affine integer model. -/
theorem integer_generic_module_finite (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] [Algebra A T] [Algebra ℚ T]
    [Algebra.FiniteType ℚ T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T] :
    Module.Finite ℚ T :=
  (Module.finite_iff_krullDimLE_zero ℚ T).mpr (integer_generic_krullDimLE_zero A T)

variable {ι : Type} [Finite ι] (O F : ι → Type) [∀ i, CommRing (O i)]
  [∀ i, CommRing (F i)] [∀ i, Algebra (O i) (F i)]

/-- Integer localization commutes with finite products. -/
theorem integer_generic_pi [∀ i, IsLocalization
    (Algebra.algebraMapSubmonoid (O i) (nonZeroDivisors ℤ)) (F i)] :
    IsLocalization (Algebra.algebraMapSubmonoid (∀ i, O i) (nonZeroDivisors ℤ)) (∀ i, F i) := by
  let M := Algebra.algebraMapSubmonoid (∀ i, O i) (nonZeroDivisors ℤ)
  have h (i : ι) : M.map (Pi.evalRingHom O i) =
      Algebra.algebraMapSubmonoid (O i) (nonZeroDivisors ℤ) := by
    ext a
    constructor
    · rintro ⟨b, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  letI (i : ι) : IsLocalization (M.map (Pi.evalRingHom O i)) (F i) := h i ▸ inferInstance
  exact (IsLocalization.iff_map_piEvalRingHom O (∀ i, F i) M).mpr inferInstance

/-- Localizing the product at a rational integer identifies it with the product of
the individual integer opens. -/
noncomputable def integerOpenPiEquiv (z : ℤ) :
    Localization.Away (z : ∀ i, O i) ≃+* ∀ i, Localization.Away (z : O i) := by
  let M := Submonoid.powers (z : ∀ i, O i)
  letI (i : ι) : IsLocalization (M.map (Pi.evalRingHom O i)) (Localization.Away (z : O i)) := by
    rw [show M.map (Pi.evalRingHom O i) = Submonoid.powers (z : O i) from
      Submonoid.map_powers (Pi.evalRingHom O i) (z : ∀ i, O i)]
    infer_instance
  letI : IsLocalization M (∀ i, Localization.Away (z : O i)) :=
    (IsLocalization.iff_map_piEvalRingHom O _ M).mpr inferInstance
  exact (IsLocalization.algEquiv M _ _).toRingEquiv

/-- A finite-type integer model which embeds in a product of number fields as its
rational generic algebra is a product of number-ring opens away from one integer. -/
theorem exists_numberRing_product_integer_open (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Algebra A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]
    (hA : Function.Injective (algebraMap A T))
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (e : T ≃+* ∀ i, K i) :
    ∃ z : ℤ, z ≠ 0 ∧ Nonempty (Localization.Away (z : A) ≃+*
      ∀ i, Localization.Away (z : NumberField.RingOfIntegers (K i))) := by
  let O' := fun i => NumberField.RingOfIntegers (K i)
  letI : Algebra A (∀ i, K i) := (e.toRingHom.comp (algebraMap A T)).toAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (∀ i, K i) :=
    (IsLocalization.isLocalization_iff_of_ringEquiv _ e).mp inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid (∀ i, O' i) (nonZeroDivisors ℤ)) (∀ i, K i) :=
    integer_generic_pi O' K
  have hi : Function.Injective (algebraMap (∀ i, O' i) (∀ i, K i)) := by
    intro x y h
    exact funext fun i => (IsFractionRing.injective (O' i) (K i)) (congrFun h i)
  obtain ⟨z,hz,⟨g⟩⟩ := exists_common_integer_open A (∀ i, K i) (∀ i, O' i) (e.injective.comp hA) hi
  exact ⟨z,hz,⟨g.trans (integerOpenPiEquiv O' z)⟩⟩

end ProfiniteDomain.Spreading
