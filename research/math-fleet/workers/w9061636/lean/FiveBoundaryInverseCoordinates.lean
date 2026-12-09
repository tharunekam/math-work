import FiveOddBoundaryValuations
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace BealCM.FiveFibre.ProjectiveCorrespondence

noncomputable section

abbrev boundaryValuationRing {L : Type*} [Field L]
    (nu : AddValuation L (WithTop ℤ)) : ValuationSubring L :=
  nu.toValuation.valuationSubring

private theorem coefficient_nonnegative
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0) (a : k) :
    0 ≤ nu (c a) := by
  by_cases zero : a = 0
  · simp [zero]
  · rw [coefficients a zero]

def boundaryCoefficientMap
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0) :
    k →+* boundaryValuationRing nu where
  toFun a := ⟨c a, coefficient_nonnegative nu c coefficients a⟩
  map_zero' := Subtype.ext (map_zero c)
  map_one' := Subtype.ext (map_one c)
  map_add' a b := Subtype.ext (map_add c a b)
  map_mul' a b := Subtype.ext (map_mul c a b)

/-- The inverse fixed-infinity coordinates have positive orders at
every pole of the odd abscissa. -/
theorem fixed_boundary_inverse_orders
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (X Y : L) (a b d : k) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (e : ℤ) (positive : 0 < e)
    (abscissa : nu X = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : nu Y = ((-5 * e : ℤ) : WithTop ℤ)) :
    nu (c b / (X - c a)) = ((2 * e : ℤ) : WithTop ℤ) ∧
      nu (Y * (c b / (X - c a)) ^ 3 / c d) = (e : WithTop ℤ) := by
  have difference : nu (X - c a) = ((-2 * e : ℤ) : WithTop ℤ) := by
    rw [nu.map_sub_eq_of_lt_left, abscissa]
    exact lt_of_lt_of_le
      (by rw [abscissa]; exact_mod_cast (show -2 * e < 0 by omega))
      (coefficient_nonnegative nu c coefficients a)
  have first : nu (c b / (X - c a)) = ((2 * e : ℤ) : WithTop ℤ) := by
    rw [nu.map_div, coefficients b nonzeroB, difference]
    change ((0 : ℤ) : WithTop ℤ) - ((-2 * e : ℤ) : WithTop ℤ) = _
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
    congr 1
    ring
  refine ⟨first, ?_⟩
  rw [nu.map_div, nu.map_mul, nu.map_pow, ordinate, first, coefficients d nonzeroD]
  change ((-5 * e : ℤ) : WithTop ℤ) + 3 • ((2 * e : ℤ) : WithTop ℤ) -
    ((0 : ℤ) : WithTop ℤ) = (e : WithTop ℤ)
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  simp only [nsmul_eq_mul]
  ring

/-- These orders apply to the actual original sextic coordinates when
the displayed fixed-infinity rational identities hold. -/
theorem fixed_boundary_original_orders
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (X Y U V : L) (s a b d : k)
    (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0) (finite : U - c s ≠ 0)
    (abscissaFormula : X = c a + c b / (U - c s))
    (ordinateFormula : Y = c d * V / (U - c s) ^ 3)
    (e : ℤ) (positive : 0 < e)
    (abscissa : nu X = ((-2 * e : ℤ) : WithTop ℤ))
    (ordinate : nu Y = ((-5 * e : ℤ) : WithTop ℤ)) :
    nu (U - c s) = ((2 * e : ℤ) : WithTop ℤ) ∧
      nu V = (e : WithTop ℤ) := by
  have imageB : c b ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroB
  have imageD : c d ≠ 0 := by simpa only [map_zero] using c.injective.ne nonzeroD
  have difference : X - c a = c b / (U - c s) := by
    rw [abscissaFormula, add_sub_cancel_left]
  have inverseX : c b / (X - c a) = U - c s := by
    rw [difference]
    field_simp [imageB, finite]
  have inverseY : Y * (c b / (X - c a)) ^ 3 / c d = V := by
    rw [inverseX, ordinateFormula]
    field_simp [imageD, finite]
  obtain ⟨first, second⟩ :=
    fixed_boundary_inverse_orders nu c coefficients X Y a b d nonzeroB nonzeroD
      e positive abscissa ordinate
  exact ⟨by rw [inverseX] at first; exact first,
    by rw [inverseY] at second; exact second⟩

/-- The residue of the genuine valuation ring vanishes exactly at
strictly positive additive order. -/
theorem boundary_residue_zero_iff
    {L : Type*} [Field L] (nu : AddValuation L (WithTop ℤ))
    (z : boundaryValuationRing nu) :
    IsLocalRing.residue (boundaryValuationRing nu) z = 0 ↔
      0 < nu (z : L) := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (boundaryValuationRing nu)) z = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Valuation.mem_maximalIdeal_iff (K := L) (v := nu.toValuation) (a := z)

/-- The original coordinates give actual elements of the boundary
valuation ring with residue equal to the exceptional first point. -/
theorem boundary_original_residues
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (U V : L) (s : k) (e : ℤ) (positive : 0 < e)
    (abscissa : nu (U - c s) = ((2 * e : ℤ) : WithTop ℤ))
    (ordinate : nu V = (e : WithTop ℤ)) :
    ∃ u v : boundaryValuationRing nu,
      (u : L) = U ∧ (v : L) = V ∧
      IsLocalRing.residue (boundaryValuationRing nu) u =
        IsLocalRing.residue (boundaryValuationRing nu)
          (boundaryCoefficientMap nu c coefficients s) ∧
      IsLocalRing.residue (boundaryValuationRing nu) v = 0 := by
  have positiveU : 0 < nu (U - c s) := by
    rw [abscissa]
    exact_mod_cast (show 0 < 2 * e by omega)
  have positiveV : 0 < nu V := by
    rw [ordinate]
    exact_mod_cast positive
  have regularU : 0 ≤ nu U := by
    have bound := nu.map_le_add positiveU.le (coefficient_nonnegative nu c coefficients s)
    simpa only [sub_add_cancel] using bound
  let u : boundaryValuationRing nu := ⟨U, regularU⟩
  let v : boundaryValuationRing nu := ⟨V, positiveV.le⟩
  refine ⟨u, v, rfl, rfl, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub]
    apply (boundary_residue_zero_iff nu _).mpr
    exact positiveU
  · exact (boundary_residue_zero_iff nu v).mpr positiveV

#print axioms fixed_boundary_inverse_orders
#print axioms fixed_boundary_original_orders
#print axioms boundary_residue_zero_iff
#print axioms boundary_original_residues

end
end BealCM.FiveFibre.ProjectiveCorrespondence
