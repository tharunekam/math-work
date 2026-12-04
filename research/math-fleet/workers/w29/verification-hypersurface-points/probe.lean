import OMAStatements.S_mo_361229

/-! Exact field-valued points of a primitive affine hypersurface.
All declarations below are new proofs using the pinned Mathlib quotient API. -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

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
  exact (Polynomial.hom_eval₂ (AdjoinRoot.of P) φ.toRingHom P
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

#print axioms ProfiniteDomain.PointBounds.hypersurface_hom_equiv_zeroSet
#print axioms ProfiniteDomain.PointBounds.card_hypersurface_quotient_hom_eq_zeroSet
