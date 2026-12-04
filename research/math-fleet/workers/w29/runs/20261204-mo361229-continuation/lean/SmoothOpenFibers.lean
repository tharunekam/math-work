import ArithmeticSpreading
import SmoothPrimeFiber
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Localization.Away.Basic

namespace ProfiniteDomain.Reducedness

open scoped TensorProduct

/-- The special fiber of a smooth integer algebra at a rational prime is reduced. -/
theorem reduced_mod_prime_of_smooth_int (A : Type) [CommRing A] [Algebra.Smooth ℤ A]
    (p : ℕ) [Fact p.Prime] : IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let e : (ℤ ⧸ I) ≃ₐ[ℤ] ZMod p :=
    { __ := Int.quotientSpanNatEquivZMod p
      commutes' := fun x ↦ by simp }
  let T := (ZMod p) ⊗[ℤ] A
  letI : IsReduced T := reduced_of_smooth_prime_field p T
  let eqv := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).toRingEquiv.trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : A ≃ₐ[ℤ] A)).toRingEquiv
  have hI : I.map (algebraMap ℤ A) = Ideal.span {(p : A)} := by simp [I, Ideal.map_span]
  rw [← hI]
  exact isReduced_of_injective eqv eqv.injective

/-- If h remains regular on the fiber A/p, then A/p embeds into the fiber of
the principal open A[1/h]. This proof clears a single denominator in the domain A. -/
theorem reduced_mod_prime_of_regular_away (A : Type) [CommRing A] [IsDomain A]
    (h : A) (h0 : h ≠ 0) (p : ℕ)
    (hreg : Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x))
    [IsReduced (Localization.Away h ⧸ Ideal.span {(p : Localization.Away h)})] :
    IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let B := Localization.Away h
  let g := algebraMap A B
  let I := Ideal.span {(p : A)}
  let q := Ideal.Quotient.mk I
  let J := Ideal.span {(p : B)}
  let f := (Ideal.Quotient.mk J).comp g
  have hginj : Function.Injective g :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have ker : RingHom.ker f = I := by
    ext a
    constructor
    · intro ha
      change Ideal.Quotient.mk J (g a) = 0 at ha
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj h t
      have hab : a * h ^ k = (p : A) * b := by
        apply hginj
        rw [map_mul, map_pow, ht, mul_assoc, hb, map_mul, map_natCast]
      have hq : q (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hq0 : q h ^ k * q a = 0 := by
        have he := congrArg q hab
        rwa [map_mul, map_pow, map_mul, hq, zero_mul, mul_comm] at he
      have powreg (n : ℕ) : Function.Injective (fun x : A ⧸ I ↦ q h ^ n * x) := by
        induction n with
        | zero => intro x y hh; simpa only [pow_zero, one_mul] using hh
        | succ n ih =>
          intro x y hh
          exact ih (hreg (by simpa only [pow_succ', mul_assoc] using hh))
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact powreg k (by simpa only [mul_zero] using hq0)
    · intro ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk J (g a) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      exact ⟨g b, by rw [hb, map_mul, map_natCast]⟩
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- A nonempty smooth principal open in a finite-type integer domain gives
reduced special fibers at all rational primes outside one integer. -/
theorem good_fibers_of_smooth_principal_open (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (h : A) (h0 : h ≠ 0) [hs : Algebra.Smooth ℤ (Localization.Away h)] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N, hN, hgood⟩ := regular_element_spreads A h (fun _ _ hh ↦ mul_left_cancel₀ h0 hh)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd
  letI : Fact p.Prime := ⟨hp⟩
  let B := Localization.Away h
  have canon : @Algebra.Smooth ℤ _ B _ (Ring.toIntAlgebra B) :=
    (congrArg (fun a : Algebra ℤ B ↦ @Algebra.Smooth ℤ _ B _ a)
      (Subsingleton.elim (inferInstance : Algebra ℤ B) (Ring.toIntAlgebra B))).mp hs
  letI := @reduced_mod_prime_of_smooth_int B _ canon p inferInstance
  exact reduced_mod_prime_of_regular_away A h h0 p (hgood p hp hpd)

end ProfiniteDomain.Reducedness
