module

public import IntegerOpenNormalization
public import NormalizedOpenDimension
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Components

/-- The integral polynomial normalization on one integer open is a finite
module extension, since the target remains of finite type over the integers. -/
theorem exists_integer_open_finite_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.Finite
          (A := MvPolynomial (Fin n) (Localization.Away z))
          (B := Localization.Away (z : A)) f := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  have hcomp : RingHom.FiniteType (A := ℤ) (B := T)
      (f.comp (algebraMap ℤ D)) := by
    rw [show f.comp (algebraMap ℤ D) = algebraMap ℤ T from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : RingHom.FiniteType (A := D) (B := T) f :=
    RingHom.FiniteType.of_comp_finiteType (A := ℤ) (B := D) (C := T)
      (f := algebraMap ℤ D) (g := f) hcomp
  exact ⟨z, hz, n, f, hf, hfi.to_finite hft⟩

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- On a principal integer open, every component of the target has the
common dimension of the normalized source. The two rings are matched by their
actual profinite completions. -/
theorem exists_integer_open_component_dimensions {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ P : minimalPrimes (Localization.Away (z : S)),
      ringKrullDim (Localization.Away (z : S) ⧸ P.1) =
        ringKrullDim (Localization.Away (z : R)) := by
  obtain ⟨z, hz, hd⟩ := Components.exists_uniform_integer_open_dimension R
  exact ⟨z, hz, fun P => localized_componentDimension_eq e z hd P⟩

end ProfiniteDomain.Decomposition
