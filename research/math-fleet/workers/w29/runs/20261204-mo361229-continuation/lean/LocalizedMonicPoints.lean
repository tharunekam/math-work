namespace ProfiniteDomain.PointBounds

/-- A point commutes with all localized coefficients as soon as it commutes with
the old coefficients, by uniqueness of homomorphisms out of a localization. -/
noncomputable def localized_coefficient_hom_equiv
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [CommRing F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A]
    [Algebra O F] [Algebra L F] [IsScalarTower O L F]
    (s : O) [IsLocalization.Away s L] : (A →ₐ[O] F) ≃ (A →ₐ[L] F) where
  toFun f := { f.toRingHom with
    commutes' := fun x => DFunLike.congr_fun
      ((IsLocalization.algHom_subsingleton (Submonoid.powers s)).elim
        (f.comp (IsScalarTower.toAlgHom O L A)) (IsScalarTower.toAlgHom O L F)) x }
  invFun f := f.restrictScalars O
  left_inv f := AlgHom.ext fun _ => rfl
  right_inv f := AlgHom.ext fun _ => rfl

/-- A prime dividing the coefficient denominator has no points on the model. -/
theorem no_points_of_localized_coefficient_zero
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [Field F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A] [Algebra O F]
    (s : O) [IsLocalization.Away s L] (hs : algebraMap O F s = 0) : IsEmpty (A →ₐ[O] F) := by
  refine ⟨fun f => ?_⟩
  have hu := ((IsLocalization.Away.algebraMap_isUnit (S := L) s).map (algebraMap L A)).map f.toRingHom
  apply hu.ne_zero
  change f (algebraMap L A (algebraMap O L s)) = 0
  rw [← IsScalarTower.algebraMap_apply O L A, f.commutes, hs]

/-- A monic model over an open of the base has degree-times-volume as upper
bound over every finite field on the original base, including excluded primes. -/
theorem monic_localized_model_points_le
    (O F : Type*) [CommRing O] [Field F] [Finite F] [Algebra O F] (s : O)
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) (hQ : Q.Monic) :
    let L := Localization.Away s
    let A := Polynomial (MvPolynomial (Fin d) L) ⧸ Ideal.span {Q}
    letI : Algebra O A := ((algebraMap L A).comp (algebraMap O L)).toAlgebra
    Nat.card (A →ₐ[O] F) ≤ Q.natDegree * Nat.card F ^ d := by
  let L := Localization.Away s
  let A := Polynomial (MvPolynomial (Fin d) L) ⧸ Ideal.span {Q}
  letI : Algebra O A := ((algebraMap L A).comp (algebraMap O L)).toAlgebra
  letI : IsScalarTower O L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases h : algebraMap O F s = 0
  · letI := no_points_of_localized_coefficient_zero O L A F s h
    simp
  · let j : L →+* F := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr h)
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr h) x).symm
    apply (Nat.card_congr (localized_coefficient_hom_equiv O L A F s)).le.trans
    exact monic_model_points_le L F d Q hQ

end ProfiniteDomain.PointBounds
