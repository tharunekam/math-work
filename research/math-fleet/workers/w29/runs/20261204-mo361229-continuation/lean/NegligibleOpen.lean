module

public import ArithmeticBoundaryMass
public import ArithmeticPointBound

@[expose] public section

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField Filter Topology

/-- Every characteristic-zero integral affine scheme of finite type over the
integers has a nonempty principal integer open whose logarithmically normalized
closed-point mass is zero one exponent above its absolute dimension. -/
theorem exists_integer_open_negligible_mass (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      (∀ t > 0, Summable (pointWeight (Localization.Away (z : A)) d (1 + t))) ∧
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (z : A)),
        pointWeight (Localization.Away (z : A)) d (1 + t) m) / Real.log (1 / t))
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  obtain ⟨z, hz, d, M, hdim, hbound⟩ := PointBounds.intrinsic_integer_open_point_bound A
  let T := Localization.Away (z : A)
  letI : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI : Algebra (RingOfIntegers ℚ) T :=
    ((algebraMap ℤ T).comp Rat.ringOfIntegersEquiv.toRingHom).toAlgebra
  refine ⟨z, hz, d, hdim, lower_dimensional_mass_order_zero ℚ T d M ?_⟩
  intro p F _ _ _
  exact (coefficient_points_le_ambient ℚ T p F).trans (hbound F).2

end ProfiniteDomain.ArithmeticGlobalMass
