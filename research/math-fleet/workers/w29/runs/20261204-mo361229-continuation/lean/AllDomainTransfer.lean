namespace ProfiniteDomain

open OMA.S_mo_361229

/-- Domain transfer for abstractly isomorphic profinite completions of arbitrary
finite-type commutative rings over the integers. -/
theorem profinite_completion_domain_transfer : ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂],
    Algebra.FiniteType ℤ R₁ → Algebra.FiniteType ℤ R₂ →
    Nonempty (profCompl R₁ ≃+* profCompl R₂) → IsDomain R₁ → IsDomain R₂ := by
  intro R S _ _ hR hS he hr
  letI : Algebra.FiniteType ℤ R := hR
  letI : Algebra.FiniteType ℤ S := hS
  letI : IsDomain R := hr
  obtain ⟨e⟩ := he
  rcases CharP.exists' R with hc | ⟨p,hp,hc⟩
  · letI : CharZero R := hc
    exact TwoComponentMass.charZero_domain_transfer_of_positive_uniform_mass
      TwoComponentMass.uniform_arithmetic_domain_mass e
  · letI : Fact p.Prime := hp
    letI : CharP R p := hc
    exact PrimeEndgame.prime_characteristic_domain_transfer p R S e hr

end ProfiniteDomain
