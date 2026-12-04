module

public import RegularIntegers
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- If every nonzero integer acts regularly, every irreducible component
has characteristic zero. Minimal primes contain only zero divisors. -/
theorem minimalQuotient_charZero_of_regularIntegers {A : Type*} [CommRing A]
    (hreg : ∀ a : ℤ, a ≠ 0 → Function.Injective (fun x : A => (a : A) * x))
    (P : minimalPrimes A) : CharZero (A ⧸ P.1) := by
  let g : ℤ →+* A ⧸ P.1 := Int.castRingHom (A ⧸ P.1)
  have hk : RingHom.ker g = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro a ha
    change a = 0
    by_contra ha0
    have haP : (a : A) ∈ P.1 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (a : A ⧸ P.1) = 0 at ha
      simpa only [map_intCast] using ha
    have hr : (a : A) ∈ nonZeroDivisors A :=
      isRegular_iff_mem_nonZeroDivisors.mp
        (isLeftRegular_iff_isRegular.mp (hreg a ha0))
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes haP P.property hr
  exact (RingHom.charZero_iff (R := ℤ) (S := A ⧸ P.1) (ϕ := g)
    ((RingHom.injective_iff_ker_eq_bot g).mpr hk)).mp inferInstance

/-- Integer regularity of the target survives every principal localization,
because a localization is flat over its source. -/
theorem target_integer_open_int_mul_injective {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z a : ℤ) (ha : a ≠ 0) :
    Function.Injective
      (fun x : Localization.Away (z : S) => (a : Localization.Away (z : S)) * x) := by
  let T := Localization.Away (z : S)
  let : Module.Flat S T := IsLocalization.flat T (Submonoid.powers (z : S))
  have hr : IsRegular (a : S) :=
    isLeftRegular_iff_isRegular.mp (Reducedness.charZero_int_mul_injective e a ha)
  have hflat := Module.Flat.isSMulRegular_of_isRegular (M := T) hr
  intro x y hxy
  apply hflat
  simpa only [Algebra.smul_def, map_intCast] using hxy

/-- Every minimal-prime quotient of the target integer open has characteristic
zero, as forced by the actual profinite-completion equivalence. -/
theorem target_integer_open_component_charZero {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (P : minimalPrimes (Localization.Away (z : S))) :
    CharZero (Localization.Away (z : S) ⧸ P.1) :=
  minimalQuotient_charZero_of_regularIntegers
    (fun a ha => target_integer_open_int_mul_injective e z a ha) P

end ProfiniteDomain.Decomposition
