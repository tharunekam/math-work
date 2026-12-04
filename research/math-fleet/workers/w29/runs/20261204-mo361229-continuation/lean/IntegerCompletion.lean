module

public import FiniteTypeEquivalence
public import RegularIntegers

@[expose] public section

namespace ProfiniteDomain.IntegerCompletion

open OMA.S_mo_361229

/-- Powers detect ideal membership over the integers; this applies to nonradical
ideals too, since both the tested integer and the ideal are raised to the same power. -/
theorem int_mem_of_pow_mem_pow (I : Ideal ℤ) (a : ℤ) (n : ℕ) (hn : n ≠ 0)
    (ha : a ^ n ∈ I ^ n) : a ∈ I := by
  obtain ⟨g, rfl⟩ : ∃ g : ℤ, I = Ideal.span {g} := ⟨_, (Ideal.span_singleton_generator I).symm⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  apply Ideal.mem_span_singleton.mpr
  first
  | exact (Int.pow_dvd_pow_iff hn).mp ha
  | exact (Int.pow_dvd_pow_iff (Nat.pos_of_ne_zero hn)).mp ha
  | exact?

/-- Squaring detects zero in the registered integer completion by testing each
finite quotient modulo I through the larger finite quotient modulo I squared. -/
theorem reduced_int_completion : IsReduced (profCompl ℤ) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl ℤ))) 2 (by decide)).mpr
  intro x hx
  change x^2 = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  let : Finite (ℤ ⧸ I.1) := I.2
  let J : FinIdeal ℤ := ⟨I.1^2, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) 2⟩
  have leI : J.1 ≤ I.1 := Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hp : (x.val J)^2 = 0 := congrArg (fun z : profCompl ℤ => z.val J) hx
  have ham : a^2 ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hp]
  change x.val I = 0
  rw [← x.property J I leI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (int_mem_of_pow_mem_pow I.1 a 2 (by decide) ham)

/-- Source equal to the integers: reducedness transfers to every finite-type target. -/
theorem reduced_of_int_source {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]
    (e : profCompl ℤ ≃+* profCompl S) : IsReduced S := by
  let : IsReduced (profCompl ℤ) := reduced_int_completion
  exact isReduced_of_injective (e.symm.toRingHom.comp (Reducedness.faithfulCompletionMap S))
    (e.symm.injective.comp (Reducedness.faithfulCompletionMap_injective S))

end ProfiniteDomain.IntegerCompletion
