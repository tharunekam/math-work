import OMAStatements.S_mo_361229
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


namespace ProfiniteDomain.PointBounds

open Polynomial

/-- A monic equation gives a point bound in every characteristic, even on
exceptional fibers where geometric irreducibility can fail. -/
theorem monic_model_points_le (O F : Type*) [CommRing O] [Field F] [Finite F]
    [Algebra O F] (d : ℕ) (P : Polynomial (MvPolynomial (Fin d) O)) (hP : P.Monic) :
    Nat.card ((Polynomial (MvPolynomial (Fin d) O) ⧸ Ideal.span {P}) →ₐ[O] F) ≤
      P.natDegree * Nat.card F ^ d := by
  classical
  letI := Fintype.ofFinite F
  let ev (x : Fin d → F) := MvPolynomial.eval₂Hom (algebraMap O F) x
  let h (x : Fin d → F) := P.map (ev x)
  let T : Finset ((Fin d → F) × F) := Finset.univ.filter fun v => P.eval₂ (ev v.1) v.2 = 0
  have hsub : T ⊆ Finset.univ.biUnion (fun x : Fin d → F => {x} ×ˢ (h x).roots.toFinset) := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨v.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hP.map (ev v.1)).ne_zero).mpr
    change (P.map (ev v.1)).eval v.2 = 0
    simpa only [Polynomial.eval_map] using (Finset.mem_filter.mp hv).2
  have bound : T.card ≤ (Finset.univ : Finset (Fin d → F)).card * P.natDegree := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro x _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  rw [card_hypersurface_quotient_hom_eq_zeroSet, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, mul_comm] using bound

end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A monic model over the integer localization of a number ring is of finite
type over the canonical integer algebra, including when presented by AdjoinRoot. -/
theorem number_ring_monic_adjoinRoot_int_finiteType (K : Type) [Field K] [NumberField K]
    (s : ℤ) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hQ : Q.Monic) :
    @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) := by
  let O := NumberField.RingOfIntegers K
  let L := Localization.Away (s : O)
  let V := MvPolynomial (Fin d) L
  let A := AdjoinRoot Q
  have hL : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (S := O) inferInstance inferInstance
  have hV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (S := L) hL inferInstance
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have hA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := V) hV inferInstance
  have transfer {β γ : Algebra ℤ A} (h : @Algebra.FiniteType ℤ A _ _ β) :
      @Algebra.FiniteType ℤ A _ _ γ := (Subsingleton.elim β γ) ▸ h
  exact transfer hA

/-- The AdjoinRoot presentation and the literal principal ideal quotient have
the identical points over every coefficient ring mapping into the polynomial base. -/
def monic_model_quotient_points_equiv (O L F : Type*) [CommRing O] [CommRing L] [CommRing F]
    [Algebra O L] [Algebra O F] {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    (AdjoinRoot Q →ₐ[O] F) ≃ ((Polynomial (MvPolynomial ι L) ⧸ Ideal.span {Q}) →ₐ[O] F) := by
  first
  | exact Equiv.refl _
  | exact { toFun := fun f => { f.toRingHom with commutes' := f.commutes }
            invFun := fun f => { f.toRingHom with commutes' := f.commutes }
            left_inv := fun _ => AlgHom.ext fun _ => rfl
            right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- After extension of the coefficient map to a field, the count computed with
AdjoinRoot coincides with the count on the literal specialized hypersurface. -/
theorem adjoinRoot_specialization_points (L F : Type*) [CommRing L] [Field F] [Algebra L F]
    {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) = Nat.card ((Polynomial (MvPolynomial ι F) ⧸
      Ideal.span {Q.map (MvPolynomial.map (algebraMap L F))}) →ₐ[F] F) :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).trans
    (monic_model_specialization_points L F Q)

/-- All field-valued points obey the same monic degree bound in the
AdjoinRoot presentation. -/
theorem adjoinRoot_points_le (L F : Type*) [CommRing L] [Field F] [Finite F] [Algebra L F]
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) L)) (hQ : Q.Monic) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) ≤ Q.natDegree * Nat.card F ^ d :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).le.trans
    (monic_model_points_le L F d Q hQ)

end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.number_ring_monic_adjoinRoot_int_finiteType
#print axioms ProfiniteDomain.PointBounds.monic_model_quotient_points_equiv
#print axioms ProfiniteDomain.PointBounds.adjoinRoot_specialization_points
#print axioms ProfiniteDomain.PointBounds.adjoinRoot_points_le
