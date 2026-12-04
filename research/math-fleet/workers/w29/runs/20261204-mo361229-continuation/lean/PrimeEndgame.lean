module

public import GlobalDimensionTransfer
public import FieldAlgebraDimension
public import FrobeniusDescent
public import RealPointMass

@[expose] public section

namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass Filter Topology

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- In prime characteristic, all minimal components of the target have the source's
dimension. This comparison uses the actual local rings and the unconditional field theorem. -/
theorem components_same_dimension [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (P : minimalPrimes S) :
    ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  have hft : (algebraMap (ZMod p) R).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [show (algebraMap (ZMod p) R).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ R from
      Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType (ZMod p) R := RingHom.finiteType_algebraMap.mp hft
  apply componentDimension_eq_of_sourceClosedDimensions e _ P
  intro m
  exact Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m.1

/-- For a source domain in prime characteristic the geometric and reducedness inputs
are discharged: a leading-term estimate at the common dimension on each side suffices. -/
theorem domain_of_prime_characteristic_mass [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : ringKrullDim R = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  apply domain_transfer_of_mass_estimates e inferInstance (Reducedness.reduced_of_completion_equiv_charP p e) d _ _ r s
  · intro P
    have hb : P.1 = ⊥ := by
      have h := P.property
      rw [IsDomain.minimalPrimes_eq_singleton_bot R] at h
      exact h
    rw [hb]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans hd
  · intro P
    exact (components_same_dimension p e P).trans hd

end ProfiniteDomain.PrimeEndgame
