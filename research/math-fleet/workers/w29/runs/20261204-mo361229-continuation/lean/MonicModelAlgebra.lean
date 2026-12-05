import ArithmeticFiberPointEquiv
import MonicFiberUpperBound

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
