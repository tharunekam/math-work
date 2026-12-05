import OMAStatements.S_mo_361229
import W29PrimeComponents

namespace ProfiniteDomain.PointBounds

open scoped TensorProduct

/-- Uniform geometric point count on every positive-dimensional geometrically
integral affine algebra over a finite field. -/
theorem geometric_affine_point_threshold
    (k B : Type) [Field k] [Finite k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ)
    (hd : ringKrullDim B = (n : WithBot ℕ∞) + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε := by
  apply geometric_point_threshold_of_generic_models k B n hd
  intro K _ _ _ _ A _ _ z hz
  letI : Algebra.IsGeometricallyIrreducible k K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae k K
      (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k)).out 3 4).mp
        (inferInstance : IrreducibleSpace (PrimeSpectrum (K ⊗[k] AlgebraicClosure k)))
  exact exists_affine_point_threshold_of_transcendental k K A hz

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229

/-- The prime-characteristic case of the registered profinite domain-transfer question. -/
theorem prime_characteristic_domain_transfer
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (domain : IsDomain R) : IsDomain S := by
  letI := domain
  apply domain_of_prime_periodic_estimate p R S e
  intro A _ _ _ _ d hd
  obtain ⟨r, hr, hp⟩ := PointBounds.integral_periodic_threshold_of_geometric (ZMod p) A d hd
    (fun E B _ _ _ _ _ _ n => PointBounds.geometric_affine_point_threshold E B n)
  obtain ⟨M, hM⟩ := hp (1/4) (by norm_num)
  refine ⟨r, hr, M, fun F _ _ _ hF => ?_⟩
  have h := hM F hF
  split_ifs at h <;> simpa [FrobeniusCounts.orbitContribution, *] using h

end ProfiniteDomain.PrimeEndgame

#print axioms ProfiniteDomain.PointBounds.geometric_affine_point_threshold
#print axioms ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer
