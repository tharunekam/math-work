import OMAStatements.S_mo_361229

namespace ProfiniteDomain.Spreading

open scoped nonZeroDivisors

/-- A fraction field of a localization at regular elements is a fraction field
of the original domain too, compatibly with the specified algebra maps. -/
theorem fraction_ring_before_localization (R S K : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S] (hM : M ≤ R⁰) [IsFractionRing S K] :
    IsFractionRing R K := by
  let L := FractionRing R
  have hu (x : M) : IsUnit (algebraMap R L x) := IsLocalization.map_units L ⟨x.1, hM x.2⟩
  let j : S →+* L := IsLocalization.lift (M := M) hu
  letI : Algebra S L := j.toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (M := M) hu x).symm
  letI : IsFractionRing S L := IsFractionRing.isFractionRing_of_isLocalization M S L hM
  let e : L ≃ₐ[S] K := IsLocalization.algEquiv S⁰ L K
  exact IsFractionRing.of_algEquiv (e.restrictScalars R)

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The generic parameter field over the number field is also the fraction field
of the integral parameter ring. This permits spreading Bertini over all residual
characteristics using the original integral equation. -/
theorem fraction_ring_of_integral_parameters
    (O k E : Type*) [CommRing O] [IsDomain O] [Field k] [Field E] [Algebra O k]
    [IsFractionRing O k] (ι : Type*) [Algebra (MvPolynomial ι k) E]
    [Algebra (MvPolynomial ι O) E] [IsScalarTower (MvPolynomial ι O) (MvPolynomial ι k) E]
    [IsFractionRing (MvPolynomial ι k) E] :
    IsFractionRing (MvPolynomial ι O) E := by
  apply fraction_ring_before_localization (MvPolynomial ι O) (MvPolynomial ι k) E
    ((nonZeroDivisors O).map (MvPolynomial.C (σ := ι)))
  rintro x ⟨a, ha, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero ha))

end

end ProfiniteDomain.Spreading

#print axioms ProfiniteDomain.Spreading.fraction_ring_before_localization
#print axioms ProfiniteDomain.Spreading.fraction_ring_of_integral_parameters
