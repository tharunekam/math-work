module

public import ComponentClosedPoints
public import FiniteTypeDecomposition

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Given a component of the second ring and a basic open meeting it, the matched
closed points can be chosen with the second point in that open and every prime
below it on the specified component. -/
theorem exists_matchingPoint_on_component (e : profCompl R ≃+* profCompl S)
    (P : minimalPrimes S) (f : S) (hf : f ∉ P.1) :
    ∃ (r : MaximalSpectrum R) (s : MaximalSpectrum S),
      P.1 ≤ s.1 ∧ f ∉ s.1 ∧ (∀ J : Ideal S, J.IsPrime → J ≤ s.1 → P.1 ≤ J) ∧
      Nonempty (Completed r ≃+* Completed s) ∧ Nonempty ((R ⧸ r.1) ≃+* (S ⧸ s.1)) := by
  letI : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨s, hPs, hfs, hprivate⟩ := Components.exists_closedPoint_on_only_component P f hf
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ.symm s, s, hPs, hfs, Components.le_every_prime_below_private_closedPoint P s hprivate, ?_⟩
  simpa using hσ (σ.symm s)

end ProfiniteDomain.Decomposition
