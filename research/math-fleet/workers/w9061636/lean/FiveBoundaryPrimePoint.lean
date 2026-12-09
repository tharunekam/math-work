import FiveProjectiveBoundaryOrders
import FiveBoundaryResiduePoint

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open IntegralTower GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- Actual integral elements have nonnegative value for the prime
valuation constructed from fractional-ideal factorization. -/
theorem fractionalPlace_nonnegative_integral
    {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (q : HeightOneSpectrum R) (a : R) :
    0 ≤ fractionalPlace q (algebraMap R L a) := by
  by_cases zero : a = 0
  · simp [zero]
  have nonzero : algebraMap R L a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective R L).ne zero
  rw [fractionalPlace_nonzero q _ nonzero,
    ← FractionalIdeal.coeIdeal_span_singleton]
  exact_mod_cast FractionalIdeal.count_coe_nonneg L q (Ideal.span {a})

/-- Every prime occurring in the genuine pullback-infinity divisor
produces a finite geometric second point over the exceptional first
branch. The residue coordinates and their original representatives
are constructed in the actual prime valuation ring. -/
theorem boundary_prime_geometric_point
    {k R L : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (iota : k →+* R) (P : k[X]) (degree : P.natDegree = 5)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (iota a))
    (q : HeightOneSpectrum R)
    (boundary : 0 < FractionalIdeal.count L q
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))))
    (A B r s shift scale ordinateScale : k)
    (nonzeroS : s ≠ 0) (nonzeroScale : scale ≠ 0)
    (nonzeroOrdinate : ordinateScale ≠ 0)
    (U V z w : L) (targetX : R)
    (firstFinite : U - algebraMap R L (iota s) ≠ 0)
    (firstAbscissa : j (xcoord P) =
      algebraMap R L (iota shift) +
        algebraMap R L (iota scale) / (U - algebraMap R L (iota s)))
    (firstOrdinate : j (ycoord P) =
      algebraMap R L (iota ordinateScale) * V /
        (U - algebraMap R L (iota s)) ^ 3)
    (relation :
      correspondence (algebraMap R L (iota A)) (algebraMap R L (iota r)) U V z = 0)
    (secondPoint :
      w ^ 2 = freyValue (algebraMap R L (iota A)) (algebraMap R L (iota B)) z)
    (secondFinite : z - algebraMap R L (iota s) ≠ 0)
    (targetAbscissa : algebraMap R L targetX =
      algebraMap R L (iota shift) +
        algebraMap R L (iota scale) / (z - algebraMap R L (iota s))) :
    let nu : AddValuation L (WithTop ℤ) := fractionalPlace q
    let c := (algebraMap R L).comp iota
    let units : ∀ a : k, a ≠ 0 → nu (c a) = 0 := fun a ha =>
      fractionalPlace_unit q (iota a) ((isUnit_iff_ne_zero.mpr ha).map iota)
    let O := boundaryValuationRing nu
    let constants := (IsLocalRing.residue O).comp (boundaryCoefficientMap nu c units)
    ∃ (z0 w0 : O) (zk wk : k),
      (z0 : L) = z ∧ (w0 : L) = w ∧
      constants zk = IsLocalRing.residue O z0 ∧
      constants wk = IsLocalRing.residue O w0 ∧
      zk - s ≠ 0 ∧ correspondence A r s 0 zk = 0 ∧
      wk ^ 2 = freyValue A B zk := by
  let nu : AddValuation L (WithTop ℤ) := fractionalPlace q
  let c : k →+* L := (algebraMap R L).comp iota
  have units (a : k) (nonzero : a ≠ 0) : nu (c a) = 0 :=
    fractionalPlace_unit q (iota a) ((isUnit_iff_ne_zero.mpr nonzero).map iota)
  rcases complete_boundary_orders iota P degree j injective coefficients q with
    regular | ⟨e, positive, abscissa, ordinate, _, _⟩
  · rw [regular.2] at boundary
    exact False.elim (lt_irrefl _ boundary)
  obtain ⟨firstX, firstY⟩ :=
    fixed_boundary_original_orders nu c units (j (xcoord P)) (j (ycoord P)) U V
      s shift scale ordinateScale nonzeroScale nonzeroOrdinate firstFinite
      firstAbscissa firstOrdinate e positive abscissa ordinate
  obtain ⟨z0, w0, imageZ, imageW, separated, reducedRelation, reducedPoint⟩ :=
    boundary_second_residue_point nu c units A B r s shift scale
      nonzeroS nonzeroScale U V z w (algebraMap R L targetX) e positive
      firstX firstY relation secondPoint secondFinite targetAbscissa
      (fractionalPlace_nonnegative_integral q targetX)
  let O := boundaryValuationRing nu
  let constants : k →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp (boundaryCoefficientMap nu c units)
  obtain ⟨zk, wk, scalarZ, scalarW, relationK, pointK⟩ :=
    exceptional_residue_coordinates_are_scalars constants A B r s nonzeroS
      (IsLocalRing.residue O z0) (IsLocalRing.residue O w0) reducedRelation reducedPoint
  refine ⟨z0, w0, zk, wk, imageZ, imageW, scalarZ, scalarW, ?_, relationK, pointK⟩
  intro zero
  apply separated
  rw [← scalarZ, ← map_sub, zero, map_zero]

#print axioms fractionalPlace_nonnegative_integral
#print axioms boundary_prime_geometric_point

end
end BealCM.FiveFibre.ProjectiveCorrespondence
