namespace ProfiniteDomain.PointBounds

/-- Every nonempty principal open of an integral affine variety over a field
has the dimension of that variety. Use a closed point of the open: its
contraction is still closed and localization preserves its height. -/
theorem ringKrullDim_away_eq_of_affine_domain
    (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ringKrullDim (Localization.Away a) = ringKrullDim A := by
  let T := Localization.Away a
  letI : IsDomain T := IsLocalization.Away.isDomain T ha
  letI : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := T)
  letI : m.IsMaximal := hm
  letI : (m.under A).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint T a m).mp hm).1
  calc
    ringKrullDim T = ringKrullDim (Localization.AtPrime m) :=
      (Components.localDimension_eq_global_of_finiteType_field k T m).symm
    _ = (m.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height m _
    _ = ((m.under A).height : WithBot ℕ∞) :=
      congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞)) (IsLocalization.height_under (Submonoid.powers a) m).symm
    _ = ringKrullDim (Localization.AtPrime (m.under A)) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height _ _).symm
    _ = ringKrullDim A := Components.localDimension_eq_global_of_finiteType_field k A (m.under A)

/-- Isomorphic dense principal opens give equality of the dimensions that occur
in the normalized point-count denominator. -/
theorem ringKrullDim_eq_of_common_principal_open
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ringKrullDim A = ringKrullDim B :=
  (ringKrullDim_away_eq_of_affine_domain k A a ha).symm.trans
    ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
      (ringKrullDim_away_eq_of_affine_domain k B b hb))

/-- The dimension of an integral monic hypersurface over n+1 coordinates is
n+1. Monicity gives a finite free module. Its nontriviality makes the inclusion
of the coefficient ring injective. -/
theorem ringKrullDim_monic_model (k : Type*) [Field k] (n : ℕ)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    [Nontrivial (AdjoinRoot P)] :
    ringKrullDim (AdjoinRoot P) = ((n : WithBot ℕ∞) + 1) := by
  let C := MvPolynomial (Fin (n + 1)) k
  let Q := AdjoinRoot P
  letI : Module.Finite C Q := hP.finite_adjoinRoot
  letI : Module.Free C Q := hP.free_adjoinRoot
  have h : ringKrullDim Q = ringKrullDim C :=
    ringKrullDim_eq_of_injective_integral C Q (FaithfulSMul.algebraMap_injective C Q)
  rw [h]
  change ringKrullDim (MvPolynomial (Fin (n + 1)) k) = _
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]

end ProfiniteDomain.PointBounds
