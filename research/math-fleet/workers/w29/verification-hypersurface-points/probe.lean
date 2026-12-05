import OMAStatements.S_mo_361229

namespace ProfiniteDomain.PointBounds

open Polynomial

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
variable {ι : Type*}

/-- The evaluations of the coefficient variables and the adjoined root satisfy
the defining polynomial for every algebra homomorphism out of its quotient. -/
theorem hypersurface_hom_relation (P : Polynomial (MvPolynomial ι k))
    (φ : AdjoinRoot P →ₐ[k] F) :
    Polynomial.eval₂
      (MvPolynomial.eval₂Hom (algebraMap k F)
        (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))))
      (φ (AdjoinRoot.root P)) P = 0 := by
  have hcoeff :
      (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))) :
        MvPolynomial ι k →ₐ[k] F) =
      φ.comp (AdjoinRoot.ofAlgHom k P) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  change Polynomial.eval₂
    (MvPolynomial.aeval (fun i => φ (AdjoinRoot.of P (MvPolynomial.X i)))).toRingHom
    (φ (AdjoinRoot.root P)) P = 0
  rw [hcoeff]
  change Polynomial.eval₂ (φ.toRingHom.comp (AdjoinRoot.of P))
    (φ (AdjoinRoot.root P)) P = 0
  exact (Polynomial.hom_eval₂ P (AdjoinRoot.of P) φ.toRingHom
    (AdjoinRoot.root P)).symm.trans (by rw [AdjoinRoot.eval₂_root, map_zero])

/-- Actual algebra maps from the hypersurface quotient correspond bijectively
to its full coordinate/root zero set. No field-size or smoothness assumption is needed. -/
noncomputable def hypersurface_hom_equiv_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    (AdjoinRoot P →ₐ[k] F) ≃
      {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} where
  toFun φ := ⟨((fun i => φ (AdjoinRoot.of P (MvPolynomial.X i))),
    φ (AdjoinRoot.root P)), hypersurface_hom_relation P φ⟩
  invFun xy := AdjoinRoot.liftAlgHom P (MvPolynomial.aeval xy.1.1) xy.1.2 xy.2
  left_inv φ := by
    apply AdjoinRoot.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) (C (MvPolynomial.X i)) =
          φ (AdjoinRoot.of P (MvPolynomial.X i))
      simp
    · change Polynomial.eval₂
        (MvPolynomial.aeval (fun j => φ (AdjoinRoot.of P (MvPolynomial.X j)))).toRingHom
        (φ (AdjoinRoot.root P)) X = φ (AdjoinRoot.root P)
      rw [Polynomial.eval₂_X]
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom
        xy.1.2 (C (MvPolynomial.X i)) = xy.1.1 i
      simp
    · change Polynomial.eval₂ (MvPolynomial.aeval xy.1.1).toRingHom xy.1.2 X = xy.1.2
      rw [Polynomial.eval₂_X]

/-- The coordinate count used by the line-incidence estimate is exactly the
field-valued algebra-hom count of the affine hypersurface. -/
theorem card_hypersurface_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card (AdjoinRoot P →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  Nat.card_congr (hypersurface_hom_equiv_zeroSet P)

/-- The same equality in the literal quotient notation used by the primitive
principal-open chart. -/
theorem card_hypersurface_quotient_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    Nat.card ((Polynomial (MvPolynomial ι k) ⧸ Ideal.span {P}) →ₐ[k] F) =
      Nat.card {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  card_hypersurface_hom_eq_zeroSet P

end ProfiniteDomain.PointBounds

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

#print axioms ProfiniteDomain.PointBounds.coefficient_fiber_points_equiv
#print axioms ProfiniteDomain.PointBounds.monic_model_specialization_points
