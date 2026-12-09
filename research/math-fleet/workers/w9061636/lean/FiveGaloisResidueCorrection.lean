import FiveLocalResidueCorrection
import Mathlib.RingTheory.Invariant.Galois

namespace FiveGaloisResidueCorrection

variable (A F E B : Type*) [CommRing A] [Field F] [Field E] [CommRing B]
  [Algebra A F] [IsFractionRing A F] [Algebra F E] [Algebra A E]
  [IsScalarTower A F E] [Algebra A B] [Algebra B E] [IsScalarTower A B E]
  [IsFractionRing B E] [IsIntegralClosure B A E] [IsIntegrallyClosed A]
  [FiniteDimensional F E] [IsGalois F E] [IsLocalRing B]
  (P : Ideal A) [(IsLocalRing.maximalIdeal B).LiesOver P]

/-- The correction is an automorphism of the actual finite Galois extension. -/
theorem exists_correcting_automorphism
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) :
    ∃ g : E ≃ₐ[F] E,
      ∀ b, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B)
          (galRestrict A F E B g (σ b)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := by
  haveI : Finite (B ≃ₐ[A] B) :=
    Finite.of_surjective (galRestrict A F E B) (galRestrict A F E B).surjective
  haveI : Algebra.IsInvariant A B (B ≃ₐ[A] B) :=
    Algebra.isInvariant_of_isGalois' A F E B
  obtain ⟨g, _, reduction⟩ :=
    FiveLocalResidueCorrection.corrector (B ≃ₐ[A] B) P e σ τ restriction
  refine ⟨(galRestrict A F E B).symm g.val, ?_⟩
  intro b
  rw [MulEquiv.apply_symm_apply]
  exact reduction b

/-- Correct a Galois lift and retain its action on the integral model. -/
theorem exists_corrected_galois_lift
    (K : Type*) [Field K] [Algebra K F] [Algebra K E] [IsScalarTower K F E]
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a))
    (σE : E ≃ₐ[K] E)
    (integral_lift : ∀ b, σE (algebraMap B E b) = algebraMap B E (σ b)) :
    ∃ ρ : E ≃ₐ[K] E, ∃ ρB : B ≃+* B,
      (∀ b, ρ (algebraMap B E b) = algebraMap B E (ρB b)) ∧
      (∀ a, ρB (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρB b) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := by
  obtain ⟨g, reduction⟩ :=
    exists_correcting_automorphism A F E B P e σ τ restriction
  refine ⟨σE.trans (g.restrictScalars K),
    σ.trans (galRestrict A F E B g).toRingEquiv, ?_, ?_, ?_⟩
  · intro b
    change g (σE (algebraMap B E b)) =
      algebraMap B E (galRestrict A F E B g (σ b))
    rw [integral_lift]
    exact (algebraMap_galRestrict_apply A g (σ b)).symm
  · intro a
    change galRestrict A F E B g (σ (algebraMap A B a)) =
      algebraMap A B (τ a)
    rw [restriction]
    exact (galRestrict A F E B g).commutes (τ a)
  · exact reduction

#print axioms exists_correcting_automorphism
#print axioms exists_corrected_galois_lift

end FiveGaloisResidueCorrection
