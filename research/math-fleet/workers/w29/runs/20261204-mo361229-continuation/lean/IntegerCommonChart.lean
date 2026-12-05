namespace ProfiniteDomain.Spreading

/-- Integral models of a common fraction field have isomorphic principal opens. -/
theorem common_integer_principal_open_of_same_fraction_field
    (A B K : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K]
    [Algebra A K] [Algebra B K] [IsFractionRing A K] [IsFractionRing B K]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (Localization.Away a ≃+* Localization.Away b) := by
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := common_principal_open_of_same_fraction_field ℤ A B K
  exact ⟨a,b,ha,hb,⟨e.toRingEquiv⟩⟩

end ProfiniteDomain.Spreading
