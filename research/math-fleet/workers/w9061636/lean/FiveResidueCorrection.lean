import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Data.ZMod.Basic

namespace FiveResidueCorrection

theorem nat_cast_surjective
    {R : Type*} [Semiring R] {n : Nat} [NeZero n]
    (e : R ≃+* ZMod n) : Function.Surjective (Nat.cast : Nat → R) := by
  intro a
  refine ⟨(e a).val, ?_⟩
  apply e.injective
  simpa only [map_natCast] using ZMod.natCast_zmod_val (e a)

def residueAlgEquiv
    {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {n : Nat} [NeZero n] (e : R ≃+* ZMod n) (f : S ≃+* S) : S ≃ₐ[R] S :=
  AlgEquiv.ofCommutes f fun a ↦ by
    obtain ⟨k, rfl⟩ := nat_cast_surjective e a
    simp

section FiniteCorrection

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
  [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (P : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P]

/-- Correct an actual lift by an element of the finite group fixing the coefficient ring. -/
theorem correct_residue
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a))
    (β : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q))
    (reduction : ∀ b, Ideal.Quotient.mk Q (σ b) = β (Ideal.Quotient.mk Q b)) :
    ∃ g : MulAction.stabilizer G Q,
      (∀ a, g • σ (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk Q (g • σ b) = Ideal.Quotient.mk Q b := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q β.symm
  refine ⟨g, ?_, ?_⟩
  · intro a
    rw [restriction]
    exact smul_algebraMap g (τ a)
  · intro b
    calc
      Ideal.Quotient.mk Q (g • σ b) =
          Ideal.Quotient.stabilizerHom Q P G g (Ideal.Quotient.mk Q (σ b)) := rfl
      _ = β.symm (Ideal.Quotient.mk Q (σ b)) := DFunLike.congr_fun hg _
      _ = Ideal.Quotient.mk Q b := by rw [reduction, AlgEquiv.symm_apply_apply]

/-- A cyclic residue ring makes every induced residue automorphism coefficient-linear. -/
theorem correct_residue_of_zmod
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a))
    (β : (B ⧸ Q) ≃+* (B ⧸ Q))
    (reduction : ∀ b, Ideal.Quotient.mk Q (σ b) = β (Ideal.Quotient.mk Q b)) :
    ∃ g : MulAction.stabilizer G Q,
      (∀ a, g • σ (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk Q (g • σ b) = Ideal.Quotient.mk Q b :=
  correct_residue G P Q σ τ restriction (residueAlgEquiv e β) reduction

/-- The corrected lift is a genuine ring equivalence with identity reduction. -/
theorem exists_ring_equiv_with_trivial_residue
    {n : Nat} [NeZero n] (e : (A ⧸ P) ≃+* ZMod n)
    (σ : B ≃+* B) (τ : A ≃+* A)
    (restriction : ∀ a, σ (algebraMap A B a) = algebraMap A B (τ a))
    (β : (B ⧸ Q) ≃+* (B ⧸ Q))
    (reduction : ∀ b, Ideal.Quotient.mk Q (σ b) = β (Ideal.Quotient.mk Q b)) :
    ∃ ρ : B ≃+* B,
      (∀ a, ρ (algebraMap A B a) = algebraMap A B (τ a)) ∧
      ∀ b, Ideal.Quotient.mk Q (ρ b) = Ideal.Quotient.mk Q b := by
  obtain ⟨g, restriction', reduction'⟩ :=
    correct_residue_of_zmod G P Q e σ τ restriction β reduction
  exact ⟨σ.trans (MulSemiringAction.toRingAut (MulAction.stabilizer G Q) B g),
    restriction', reduction'⟩

end FiniteCorrection

#print axioms nat_cast_surjective
#print axioms correct_residue
#print axioms correct_residue_of_zmod
#print axioms exists_ring_equiv_with_trivial_residue

end FiveResidueCorrection
