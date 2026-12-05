module

public import IndependentIntegerOpens
public import DimOneGeneric
public import NumberFieldIntegerModel

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open NumberField ProfiniteDomain.RealPointMass ProfiniteDomain.Spreading
open OMA.S_mo_361229 Filter Topology

/-- The relative-dimension-zero arithmetic leading coefficient follows
unconditionally from the Dedekind zeta pole of the fraction number field. -/
theorem mass_one_integer_open_of_dimension_one (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (hd : ringKrullDim A = (1 : WithBot ℕ∞)) :
    ∃ z : ℤ, z ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (z : A)) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  letI : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hd.le
  let K := FractionRing A
  letI : NumberField K := fraction_numberField_of_dimension_one A
  obtain ⟨z, hz, ⟨e⟩⟩ := exists_numberRing_integer_open A K
  refine ⟨z, hz, ?_⟩
  rw [normalizedMass_congr e 1]
  have h := NumberFieldClosedPointMass.principal_open_mass_order_one K (z : RingOfIntegers K)
    (Int.cast_ne_zero.mpr hz)
  apply h.congr
  intro t
  unfold normalizedMass
  simp only [Nat.cast_one, add_comm (1 : ℝ)]

/-- Only the positive-relative-dimensional arithmetic domain estimate remains
in the characteristic-zero case of the registered problem. -/
theorem charZero_domain_transfer_of_positive_relative_mass
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (k : ℕ), ringKrullDim A = ((k + 1) + 1 : ℕ) → ∃ w : ℤ, w ≠ 0 ∧
        Tendsto (normalizedMass (Localization.Away (w : A)) ((k + 1) + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) :
    IsDomain S := by
  apply charZero_domain_transfer_of_domain_integer_open_mass _ e
  intro A _ _ _ _ d hd
  cases d with
  | zero =>
    exact mass_one_integer_open_of_dimension_one A (by simpa using hd)
  | succ k =>
    exact massOpen A k hd

end ProfiniteDomain.TwoComponentMass
