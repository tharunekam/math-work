import DimOneGeneric
import NumberFieldDomainTransfer

namespace ProfiniteDomain.FiniteProductMass

open OMA.S_mo_361229

/-- Every characteristic-zero, dimension-at-most-one affine integer domain is
profinally distinguished from all finite-type integer rings which are not domains. -/
theorem domain_of_charZero_dimension_one {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R]
    [Ring.KrullDimLE 1 R] (e : profCompl R ≃+* profCompl S) : IsDomain S := by
  letI := ProfiniteDomain.Spreading.fraction_numberField_of_dimension_one R
  exact domain_of_number_field_fraction (FractionRing R) e

end ProfiniteDomain.FiniteProductMass
