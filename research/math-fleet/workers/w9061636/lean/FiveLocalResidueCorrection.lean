import FiveResidueCorrection
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic

namespace FiveLocalResidueCorrection

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
  [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (P : Ideal A) [(IsLocalRing.maximalIdeal B).LiesOver P]

/-- The local-ring structure supplies the induced residue automorphism automatically. -/
theorem corrector
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) :
    ∃ g : MulAction.stabilizer G (IsLocalRing.maximalIdeal B),
      (∀ a, g • σ (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (g • σ b) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := by
  exact FiveResidueCorrection.correct_residue_of_zmod G P
    (IsLocalRing.maximalIdeal B) e σ τ restriction
    (Ideal.quotientEquiv _ _ σ (IsLocalRing.map_ringEquiv_maximalIdeal σ).symm)
    (fun _ ↦ rfl)

/-- A coefficient automorphism with an actual local lift has a residue-trivial local lift. -/
theorem exists_ring_equiv
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a)) :
    ∃ ρ : B ≃+* B,
      (∀ a, ρ (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) (ρ b) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := by
  obtain ⟨g, restriction', reduction'⟩ := corrector G P e σ τ restriction
  exact ⟨σ.trans (MulSemiringAction.toRingAut
    (MulAction.stabilizer G (IsLocalRing.maximalIdeal B)) B g),
    restriction', reduction'⟩

#print axioms corrector
#print axioms exists_ring_equiv

end FiveLocalResidueCorrection
