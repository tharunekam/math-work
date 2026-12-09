import BadFiveKummer
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial

namespace BealCM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section
variable {R : Type*} [CommRing R]

/-- The translation of the type-B Kummer quintic at its unique root in characteristic five. -/
noncomputable def translatedQuintic (a : R) : R[X] := (taylor a) (X ^ 5 - C a)

private theorem translated_degree [Nontrivial R] (a : R) : (translatedQuintic a).natDegree = 5 := by
  rw [translatedQuintic, natDegree_taylor, natDegree_X_pow_sub_C]

private theorem translated_monic (a : R) : (translatedQuintic a).Monic := by
  change ((taylor a) (X ^ 5 - C a)).leadingCoeff = 1
  rw [leadingCoeff_taylor]
  exact monic_X_pow_sub_C a (by decide : 5 ≠ 0)

private theorem translated_expansion (a : R) :
    translatedQuintic a = X ^ 5 + C (5 * a) * X ^ 4 + C (10 * a ^ 2) * X ^ 3 +
      C (10 * a ^ 3) * X ^ 2 + C (5 * a ^ 4) * X + C (a ^ 5 - a) := by
  simp only [translatedQuintic, map_sub, taylor_X_pow, taylor_C, map_mul, map_pow,
    C_ofNat]
  ring

variable [IsDomain R]

/-- The two constant-term tests give an explicit Eisenstein certificate of degree five. -/
theorem translated_eisenstein (a : R) (hp : Prime (5 : R))
    (h₅ : (5 : R) ∣ a ^ 5 - a) (h₂₅ : ¬ (25 : R) ∣ a ^ 5 - a) :
    (translatedQuintic a).IsEisensteinAt (Ideal.span ({5} : Set R)) := by
  apply (translated_monic a).isEisensteinAt_of_mem_of_notMem
      (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  · intro k hk
    rw [translated_degree] at hk
    rw [translated_expansion, Ideal.mem_span_singleton]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    interval_cases k
    · simpa using h₅
    · simp
    · simpa using (show (5 : R) ∣ 10 * a ^ 3 from ⟨2 * a ^ 3, by ring⟩)
    · simpa using (show (5 : R) ∣ 10 * a ^ 2 from ⟨2 * a ^ 2, by ring⟩)
    · simp
  · rw [translated_expansion, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    convert h₂₅ using 1
    norm_num

/-- Irreducibility of the original, unshifted Kummer quintic over the base ring. -/
theorem kummer_quintic_irreducible (a : R) (hp : Prime (5 : R))
    (h₅ : (5 : R) ∣ a ^ 5 - a) (h₂₅ : ¬ (25 : R) ∣ a ^ 5 - a) :
    Irreducible (X ^ 5 - C a) := by
  apply (MulEquiv.irreducible_iff (taylorEquiv a)).mp
  change Irreducible (translatedQuintic a)
  exact (translated_eisenstein a hp h₅ h₂₅).irreducible
    (Ideal.isPrime_span_singleton_of_prime hp) (translated_monic a).isPrimitive
    (by rw [translated_degree]; decide)

end

/-- The particular residue assumptions of the registered Beal subproblem imply
irreducibility over the 5-adic field as well as over its integers. -/
theorem registered_quintic_five_adic (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    Irreducible ((X : Polynomial ℚ_[5]) ^ 5 - C (-12 * (y : ℚ_[5]))) := by
  let a : ℤ := -12 * y
  obtain ⟨h₅, h₂₅⟩ := shifted_constant_exact y hc
  have h₅' : (5 : ℤ_[5]) ∣ (a : ℤ_[5]) ^ 5 - a := by
    have h := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 (a ^ 5 - a)).mpr
      (by simpa [a] using h₅)
    simpa using h
  have h₂₅' : ¬ (25 : ℤ_[5]) ∣ (a : ℤ_[5]) ^ 5 - a := by
    intro hd
    apply h₂₅
    have h := (PadicInt.pow_p_dvd_int_iff (p := 5) 2 (a ^ 5 - a)).mp
      (by norm_num at hd ⊢; simpa using hd)
    norm_num [a] at h ⊢
    exact h
  have hirr := kummer_quintic_irreducible (a : ℤ_[5])
      (by simpa using (PadicInt.prime_p (p := 5))) h₅' h₂₅'
  have hprim := (monic_X_pow_sub_C (a : ℤ_[5]) (by decide : 5 ≠ 0)).isPrimitive
  have hfield := (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[5])).mp hirr
  have coefficient_image :
      algebraMap ℤ_[5] ℚ_[5] (a : ℤ_[5]) = -12 * (y : ℚ_[5]) := by
    rw [_root_.map_intCast]
    simp only [a, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coefficient_image] at hfield
  exact hfield

/-- The same registered quintic is irreducible over the rational numbers. -/
theorem registered_quintic_rational (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    Irreducible ((X : Polynomial ℚ) ^ 5 - C (-12 * (y : ℚ))) := by
  obtain ⟨h₅, h₂₅⟩ := shifted_constant_exact y hc
  have hp : Prime (5 : ℤ) := by norm_num
  have hprim := (monic_X_pow_sub_C (-12*y) (by decide : 5 ≠ 0)).isPrimitive
  have hfield := (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (kummer_quintic_irreducible (-12*y) hp h₅ h₂₅)
  have coefficient_image :
      algebraMap ℤ ℚ (-12 * y) = -12 * (y : ℚ) := by
    change ((-12 * y : ℤ) : ℚ) = -12 * (y : ℚ)
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coefficient_image] at hfield
  exact hfield

#print axioms translated_eisenstein
#print axioms kummer_quintic_irreducible
#print axioms registered_quintic_five_adic
#print axioms registered_quintic_rational

end BealCM
