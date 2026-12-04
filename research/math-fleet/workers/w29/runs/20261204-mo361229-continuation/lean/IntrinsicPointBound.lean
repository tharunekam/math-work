import AffinePointBound
import IntegralDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

namespace ProfiniteDomain.PointBounds

/-- A single constant bounds the rational points in every finite field extension
by that constant times the field cardinality to the ring's absolute dimension. -/
theorem intrinsic_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d m : ℕ, ringKrullDim A = d ∧ ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  obtain ⟨d, m, g, hinj, hfinite, bound⟩ := finite_type_point_bound k A
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hfinite
  refine ⟨d, m, (ringKrullDim_eq_of_injective_integral B A hinj).trans ?_, bound⟩
  change ringKrullDim (MvPolynomial (Fin d) k) = d
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]

end ProfiniteDomain.PointBounds
