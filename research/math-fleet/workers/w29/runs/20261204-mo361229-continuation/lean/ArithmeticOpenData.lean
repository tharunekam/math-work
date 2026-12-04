module

public import ArithmeticPointBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- One principal integer open simultaneously carries the source's finite
normalization, its intrinsic point bound, and the common dimension of every
component of the target. -/
theorem exists_arithmetic_open_data {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : R)) = (d + 1 : ℕ) ∧
      (∀ r : MaximalSpectrum (Localization.Away (z : R)),
        ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R))) ∧
      (∀ P : minimalPrimes (Localization.Away (z : S)),
        ringKrullDim (Localization.Away (z : S) ⧸ P.1) = (d + 1 : ℕ)) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : R) →+* K) ∧
          Nat.card (Localization.Away (z : R) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization R
  obtain ⟨m, hm⟩ := PointBounds.integer_open_all_field_point_bound z d f hf
  let T := Localization.Away (z : R)
  let D := MvPolynomial (Fin d) (Localization.Away z)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hzR)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  let : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hi
  have hdim : ringKrullDim T = (d + 1 : ℕ) :=
    PointBounds.integer_open_polynomial_dimension z hz d T hi
  have hclosed (r : MaximalSpectrum T) :
      ringKrullDim (Stalk r) = ringKrullDim T :=
    Components.localDimension_eq_global_of_integer_open_normalization z hz d T r.1
  exact ⟨z, hz, d, m, hdim, hclosed,
    fun P => (localized_componentDimension_eq e z hclosed P).trans hdim, hm⟩

end ProfiniteDomain.Decomposition
