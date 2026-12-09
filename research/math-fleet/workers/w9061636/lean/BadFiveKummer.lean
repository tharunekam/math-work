import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace BealCM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem registered_class_zmod (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    (y : ZMod 25) ^ 4 = 11 ∨ (y : ZMod 25) ^ 4 = 21 := by
  have cast : ((y ^ 4 % 25 : ℤ) : ZMod 25) = (y : ZMod 25) ^ 4 := by
    exact (ZMod.intCast_mod (y^4) 25).trans (Int.cast_pow y 4)
  rcases hc with h | h
  · left; rw [← cast,h]; norm_num
  · right; rw [← cast,h]; norm_num

private theorem finite_kummer : ∀ y : ZMod 25, y ^ 4 = 11 ∨ y ^ 4 = 21 →
    ((-12*y) ^ 4 = 6 ∨ (-12*y) ^ 4 = 21) ∧
    (∀ w : ZMod 25, w ^ 5 ≠ -12*y) ∧
    (-12*y)^5 - (-12*y) ≠ 0 := by decide

/-- The live fourth-power clause rules out a fifth root already modulo 25. -/
theorem fifth_root_mod25_excluded (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    ∀ w : ZMod 25, w ^ 5 ≠ -12*(y : ZMod 25) :=
  (finite_kummer _ (registered_class_zmod y hc)).2.1

/-- This is the non-fifth-power assertion in Jaswal's Definition 3.1,
over the actual 5-adic integers. -/
theorem no_fifth_root_in_five_adics (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    ¬ ∃ w : ℤ_[5], w ^ 5 = -12 * (y : ℤ_[5]) := by
  rintro ⟨w,hw⟩
  let red : ℤ_[5] →+* ZMod 25 := PadicInt.toZModPow 2
  apply fifth_root_mod25_excluded y hc (red w)
  simpa only [map_pow,map_mul,map_neg,map_ofNat,map_intCast] using congrArg red hw

/-- The constant term after translating the Kummer quintic has valuation exactly one. -/
theorem shifted_constant_exact (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    (5 : ℤ) ∣ (-12*y)^5 - (-12*y) ∧ ¬ (25 : ℤ) ∣ (-12*y)^5 - (-12*y) := by
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    have lift : ∀ a : ZMod 5, a ^ 5 - a = 0 := by decide
    exact lift _
  · intro h
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr h
    push_cast at zero
    exact (finite_kummer _ (registered_class_zmod y hc)).2.2 zero

#print axioms fifth_root_mod25_excluded
#print axioms no_fifth_root_in_five_adics
#print axioms shifted_constant_exact
end BealCM
