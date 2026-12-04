import FiniteSource
import Mathlib.RingTheory.KrullDimension.Zero

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

/-- A finite-type integer algebra whose zero ideal is a closed point is finite. -/
theorem finite_of_maximal_bot (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (closed : (⊥ : Ideal R).IsMaximal) : Finite R := by
  let : Finite (R ⧸ (⊥ : Ideal R)) :=
    ProfiniteDomain.Arithmetic.finite_closed_residue R ⟨⊥, closed⟩
  exact Finite.of_surjective (RingEquiv.quotientBot R) (RingEquiv.quotientBot R).surjective

/-- A zero-dimensional finite-type integer domain is a finite field. The field assertion
is formulated as a property of the given ring operations. -/
theorem field_and_finite_of_krullDimLE_zero (R : Type*) [CommRing R] [IsDomain R]
    [Algebra.FiniteType ℤ R] [Ring.KrullDimLE 0 R] : IsField R ∧ Finite R :=
  ⟨Ring.KrullDimLE.isField_of_isDomain, finite_of_maximal_bot R (Ideal.isPrime_bot.isMaximal')⟩

/-- If the source is a field, its finite-type hypothesis makes it finite. -/
theorem field_source_domain_transfer (K S : Type) [Field K] [CommRing S]
    (sourceFG : Algebra.FiniteType ℤ K) (targetFG : Algebra.FiniteType ℤ S)
    (equiv : Nonempty (profCompl K ≃+* profCompl S)) : IsDomain S := by
  let : Algebra.FiniteType ℤ K := sourceFG
  let : Finite K := ProfiniteDomain.Arithmetic.finite_field_of_finiteType_int K
  exact finite_source_domain_transfer K S targetFG equiv inferInstance

/-- Domain transfer for a source of Krull dimension at most zero. -/
theorem krullDimLE_zero_source_domain_transfer (R S : Type) [CommRing R] [CommRing S]
    (sourceFG : Algebra.FiniteType ℤ R) (targetFG : Algebra.FiniteType ℤ S)
    (equiv : Nonempty (profCompl R ≃+* profCompl S)) (domain : IsDomain R)
    (dim : Ring.KrullDimLE 0 R) : IsDomain S := by
  let : IsDomain R := domain
  let : Algebra.FiniteType ℤ R := sourceFG
  let : Ring.KrullDimLE 0 R := dim
  let : Finite R := (field_and_finite_of_krullDimLE_zero R).2
  exact finite_source_domain_transfer R S targetFG equiv domain

/-- The equality-of-dimensions formulation uses the domain's nontriviality. -/
theorem krullDim_zero_source_domain_transfer (R S : Type) [CommRing R] [CommRing S]
    (sourceFG : Algebra.FiniteType ℤ R) (targetFG : Algebra.FiniteType ℤ S)
    (equiv : Nonempty (profCompl R ≃+* profCompl S)) (domain : IsDomain R)
    (dim : ringKrullDim R = 0) : IsDomain S := by
  let : IsDomain R := domain
  exact krullDimLE_zero_source_domain_transfer R S sourceFG targetFG equiv domain
    (ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr dim)

end ProfiniteDomainResearch
