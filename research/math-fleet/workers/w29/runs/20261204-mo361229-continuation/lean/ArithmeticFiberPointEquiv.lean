namespace ProfiniteDomain.PointBounds

open Polynomial

/-- Actual points on the coefficient fiber are exactly points of the original algebra
over the selected coefficient map into the residue extension. -/
noncomputable def coefficient_fiber_points_equiv
    (O A F : Type*) [CommRing O] [CommRing A] [CommRing F] [Algebra O A]
    (p : Ideal O) [Algebra (O ⧸ p) F] [Algebra O F] [IsScalarTower O (O ⧸ p) F] :
    ((A ⧸ p.map (algebraMap O A)) →ₐ[O ⧸ p] F) ≃ (A →ₐ[O] F) := by
  let I := p.map (algebraMap O A)
  let restrict (g : (A ⧸ I) →ₐ[O ⧸ p] F) := (g.restrictScalars O).comp (Ideal.Quotient.mkₐ O I)
  have kills (f : A →ₐ[O] F) : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f (algebraMap O A x) = 0
    rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F]
    change algebraMap (O ⧸ p) F (Ideal.Quotient.mk p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let lift (f : A →ₐ[O] F) : (A ⧸ I) →ₐ[O ⧸ p] F :=
    { (Ideal.Quotient.liftₐ I f (kills f)).toRingHom with
      commutes' := fun x => by
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap O A r) = algebraMap (O ⧸ p) F (Ideal.Quotient.mk p r)
        rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F] <;> rfl }
  exact { toFun := restrict, invFun := lift,
          left_inv := fun g => AlgHom.ext fun x => by
            obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
            rfl,
          right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- A coefficient specialization of a monic model has precisely the same points as
the integral model over that coefficient map. Monicity is not needed for this identity. -/
theorem monic_model_specialization_points (O F : Type*) [CommRing O] [Field F]
    [Algebra O F] {ι : Type*} (P : Polynomial (MvPolynomial ι O)) :
    Nat.card ((Polynomial (MvPolynomial ι O) ⧸ Ideal.span {P}) →ₐ[O] F) =
      Nat.card ((Polynomial (MvPolynomial ι F) ⧸ Ideal.span {P.map (MvPolynomial.map (algebraMap O F))}) →ₐ[F] F) := by
  rw [card_hypersurface_quotient_hom_eq_zeroSet, card_hypersurface_quotient_hom_eq_zeroSet]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [Polynomial.eval₂_map]
  have e : (MvPolynomial.eval₂Hom (algebraMap F F) v.1).comp (MvPolynomial.map (algebraMap O F)) =
      MvPolynomial.eval₂Hom (algebraMap O F) v.1 := by
    apply RingHom.ext
    intro f
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_map_hom]
    rfl
  rw [e]

end ProfiniteDomain.PointBounds
