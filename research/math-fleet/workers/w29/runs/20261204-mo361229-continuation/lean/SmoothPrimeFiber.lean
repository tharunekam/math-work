import FrobeniusDescent
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent

namespace ProfiniteDomain.Reducedness

/-- Frobenius-root detection at an arbitrary ideal of a reduced finite-type
integer algebra of prime characteristic. No finite-index condition is needed here. -/
theorem frobenius_root_bound (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ a : R, a ^ p ∈ I ^ k → a ∈ I := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I
  have hr : I ≤ ((I ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨u + 1, Nat.succ_ne_zero _, fun a ha ↦ hk ?_⟩
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I ^ (u + 1) ≤ I ^ u) ha)

/-- A formally smooth quotient of an F-finite reduced algebra is reduced in
characteristic p. Lift the identity through a high nilpotent thickening and use
Frobenius-root detection in the presenting algebra. -/
theorem reduced_of_formallySmooth_presentation {K P A : Type}
    [CommRing K] [CommRing P] [CommRing A] [Algebra K P] [Algebra K A]
    [Algebra.FormallySmooth K A] [Algebra.FiniteType ℤ P] [IsReduced P]
    (p : ℕ) [Fact p.Prime] [CharP P p]
    (f : P →ₐ[K] A) (surj : Function.Surjective f) : IsReduced A := by
  let I := RingHom.ker (f : P →+* A)
  obtain ⟨k, hk, root⟩ := frobenius_root_bound P p I
  have hle : I ^ k ≤ I := Ideal.pow_le_self hk
  let J := I ^ k
  let g := Ideal.Quotient.liftₐ J f (fun x hx ↦ hle hx)
  have gsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := surj a
    exact ⟨Ideal.Quotient.mk J b, hb⟩
  have hker : RingHom.ker (g : P ⧸ J →+* A) = I.map (Ideal.Quotient.mk J) :=
    Ideal.ker_quotient_lift (I := J) (f : P →+* A) hle
  have nil : IsNilpotent (RingHom.ker (g : P ⧸ J →+* A)) := by
    refine ⟨k, ?_⟩
    rw [hker, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K A) g gsurj nil
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal A)) p (Fact.out : p.Prime).one_lt).mpr
  intro a ha
  change a ^ p = 0 at ha
  change a = 0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (L a)
  have hbp : b ^ p ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, hb, ← map_pow, ha, map_zero]
  have hba : f b = a := by
    change g (Ideal.Quotient.mk J b) = a
    rw [hb]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K A) g gsurj nil a
  exact hba.symm.trans (root b hbp)

/-- Every smooth algebra over the prime field is reduced. -/
theorem reduced_of_smooth_prime_field (p : ℕ) [Fact p.Prime] (A : Type)
    [CommRing A] [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A] : IsReduced A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (ZMod p) A)
  let P := MvPolynomial (Fin n) (ZMod p)
  have ft : Algebra.FiniteType ℤ P :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (ZMod p))
      (inferInstance : Algebra.FiniteType (ZMod p) P)
  letI : @Algebra.FiniteType ℤ P _ _ (Ring.toIntAlgebra P) :=
    (congrArg (fun b : Algebra ℤ P ↦ @Algebra.FiniteType ℤ P _ _ b)
      (Subsingleton.elim (inferInstance : Algebra ℤ P) (Ring.toIntAlgebra P))).mp ft
  exact reduced_of_formallySmooth_presentation p f hf

end ProfiniteDomain.Reducedness
