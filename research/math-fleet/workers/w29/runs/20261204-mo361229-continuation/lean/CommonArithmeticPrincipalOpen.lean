namespace ProfiniteDomain.Spreading

/-- Two finitely generated integral models of the same function field have
isomorphic nonempty principal opens over their original base ring. The base is
allowed to be the integers even when the relative transcendence degree is positive. -/
theorem common_principal_open_of_same_fraction_field
    (k A B K : Type*) [CommRing k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A K] [Algebra B K] [IsScalarTower k A K] [IsScalarTower k B K]
    [IsFractionRing A K] [IsFractionRing B K] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b) := by
  obtain ⟨f, hf, j, _, hj⟩ := exists_away_lift_of_finiteType_injective k A B K
    (IsScalarTower.toAlgHom k B K) (IsFractionRing.injective B K)
  let T := Localization.Away f
  let ι := awayToFraction A K f hf
  letI : Algebra B T := j.toRingHom.toAlgebra
  letI : Algebra T K := ι.toRingHom.toAlgebra
  letI : IsScalarTower k B T := IsScalarTower.of_algHom j
  letI : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq fun x =>
    (DFunLike.congr_fun hj x).symm
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : Algebra.FiniteType B T := Algebra.FiniteType.of_restrictScalars_finiteType k B T
  obtain ⟨b, hb, hU⟩ := PointBounds.exists_away_isLocalization_of_fraction_embedding B T K
    (awayToFraction_injective A K f hf)
  let U := Localization.Away (algebraMap B T b)
  letI : IsLocalization.Away b U := hU
  letI : IsDomain U := IsLocalization.Away.isDomain U hb
  letI : Algebra.IsStandardOpenImmersion A T := ⟨f, inferInstance⟩
  letI : Algebra.IsStandardOpenImmersion T U := inferInstance
  letI : Algebra.IsStandardOpenImmersion A U := Algebra.IsStandardOpenImmersion.trans A T U
  obtain ⟨a, ha⟩ := @Algebra.IsStandardOpenImmersion.exists_away A U _ _ _ inferInstance
  letI : IsLocalization.Away a U := ha
  have ha0 : a ≠ 0 := fun h => (IsLocalization.Away.algebraMap_isUnit (S := U) a).ne_zero (by simp [h])
  let ea : Localization.Away a ≃ₐ[A] U := IsLocalization.algEquiv (Submonoid.powers a) _ _
  let eb : Localization.Away b ≃ₐ[B] U := IsLocalization.algEquiv (Submonoid.powers b) _ _
  exact ⟨a,b,ha0,hb,⟨(ea.restrictScalars k).trans (eb.restrictScalars k).symm⟩⟩

end ProfiniteDomain.Spreading
