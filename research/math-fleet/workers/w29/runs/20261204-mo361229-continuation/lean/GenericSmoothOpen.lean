module

public import Mathlib

@[expose] public section

namespace ProfiniteDomain.GenericSmoothOpen

/-- For a characteristic-zero affine integral arithmetic scheme, its function field
is formally smooth even as an integer algebra. This uses the perfect base field of
rationals and the localization from the integers to the rationals. -/
theorem fraction_formallySmooth_int (R : Type) [CommRing R] [IsDomain R]
    [CharZero R] [Algebra.FiniteType ℤ R] : Algebra.FormallySmooth ℤ (FractionRing R) := by
  let : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
  let : Algebra.EssFiniteType ℤ (FractionRing R) :=
    Algebra.EssFiniteType.comp ℤ R _
  letI := IsScalarTower.of_algebraMap_eq' (show algebraMap ℤ (FractionRing R) =
      (algebraMap ℚ (FractionRing R)).comp (algebraMap ℤ ℚ) from Subsingleton.elim _ _)
  let : Algebra.EssFiniteType ℚ (FractionRing R) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ _
  let : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  exact Algebra.FormallySmooth.comp ℤ ℚ _

/-- There is a nonempty principal open that is smooth over the integers. No
geometric-reducedness spreading theorem is assumed in obtaining this open. -/
theorem exists_nonzero_smooth_open (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] : ∃ f : R, f ≠ 0 ∧ Algebra.Smooth ℤ (Localization.Away f) := by
  let : Algebra.FormallySmooth ℤ (FractionRing R) := fraction_formallySmooth_int R
  let : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    change IsLocalization (nonZeroDivisors R) _
    rw [← Ideal.primeCompl_bot]
    infer_instance
  let : Algebra.IsSmoothAt ℤ (⊥ : Ideal R) := Algebra.FormallySmooth.of_equiv
    ((FractionRing.algEquiv R (Localization.AtPrime (⊥ : Ideal R))).restrictScalars ℤ)
  let : Algebra.FinitePresentation ℤ R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,s⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ (⊥ : Ideal R)
  exact ⟨f,fun h => hf (h ▸ (⊥ : Ideal R).zero_mem),s⟩

end ProfiniteDomain.GenericSmoothOpen
