import FiveBoundaryPrimePoint

namespace BealCM.FiveFibre.ProjectiveCorrespondence

noncomputable section

/-- Reducing the actual target affine coordinates gives precisely the
fixed-infinity image of the constructed geometric second point. -/
theorem boundary_target_coordinate_residues
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (x y z w : boundaryValuationRing nu)
    (s shift scale ordinateScale zk wk : k)
    (separated : zk - s ≠ 0)
    (imageZ :
      (IsLocalRing.residue (boundaryValuationRing nu))
        (boundaryCoefficientMap nu c coefficients zk) =
          IsLocalRing.residue (boundaryValuationRing nu) z)
    (imageW :
      (IsLocalRing.residue (boundaryValuationRing nu))
        (boundaryCoefficientMap nu c coefficients wk) =
          IsLocalRing.residue (boundaryValuationRing nu) w)
    (abscissa : (x : L) = c shift + c scale / ((z : L) - c s))
    (ordinate : (y : L) =
      c ordinateScale * (w : L) / ((z : L) - c s) ^ 3) :
    let constants := (IsLocalRing.residue (boundaryValuationRing nu)).comp
      (boundaryCoefficientMap nu c coefficients)
    IsLocalRing.residue (boundaryValuationRing nu) x =
        constants (shift + scale / (zk - s)) ∧
      IsLocalRing.residue (boundaryValuationRing nu) y =
        constants (ordinateScale * wk / (zk - s) ^ 3) := by
  let O := boundaryValuationRing nu
  let residue := IsLocalRing.residue O
  let C := boundaryCoefficientMap nu c coefficients
  let constants : k →+* IsLocalRing.ResidueField O := residue.comp C
  let delta : O := z - C s
  have deltaResidue : residue delta = constants (zk - s) := by
    change residue (z - C s) = constants (zk - s)
    rw [map_sub, ← imageZ, map_sub]
    rfl
  have residueNonzero : residue delta ≠ 0 := by
    rw [deltaResidue]
    simpa only [map_zero] using constants.injective.ne separated
  have finite : (z : L) - c s ≠ 0 := by
    intro zero
    have integralZero : delta = 0 := Subtype.ext zero
    apply residueNonzero
    rw [integralZero, map_zero]
  have xProduct : (x - C shift) * delta = C scale := by
    apply Subtype.val_injective
    change ((x : L) - c shift) * ((z : L) - c s) = c scale
    rw [abscissa, add_sub_cancel_left, div_mul_cancel₀ _ finite]
  have yProduct : y * delta ^ 3 = C ordinateScale * w := by
    apply Subtype.val_injective
    change (y : L) * ((z : L) - c s) ^ 3 = c ordinateScale * (w : L)
    rw [ordinate, div_mul_cancel₀ _ (pow_ne_zero 3 finite)]
  have reducedX : (residue x - constants shift) * residue delta = constants scale := by
    simpa only [map_mul, map_sub] using congrArg residue xProduct
  have reducedY : residue y * (residue delta) ^ 3 =
      constants ordinateScale * constants wk := by
    simpa only [map_mul, map_pow, ← imageW] using congrArg residue yProduct
  have quotientX : residue x - constants shift = constants scale / residue delta :=
    (eq_div_iff residueNonzero).mpr reducedX
  have quotientY : residue y =
      (constants ordinateScale * constants wk) / (residue delta) ^ 3 :=
    (eq_div_iff (pow_ne_zero 3 residueNonzero)).mpr reducedY
  constructor
  · change residue x = constants (shift + scale / (zk - s))
    calc
      residue x = constants shift + (residue x - constants shift) := by ring
      _ = constants shift + constants scale / constants (zk - s) := by
        rw [quotientX, deltaResidue]
      _ = _ := by rw [map_add, map_div₀]
  · change residue y = constants (ordinateScale * wk / (zk - s) ^ 3)
    rw [quotientY, deltaResidue, map_div₀, map_mul, map_pow]

#print axioms boundary_target_coordinate_residues

end
end BealCM.FiveFibre.ProjectiveCorrespondence
