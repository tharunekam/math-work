import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MathFleet.W104.NegativeMersenne

variable {K : Type*} [Field K] [CharP K 2]

/-- The total negative-power map with the usual value zero at zero. -/
def powerMap (r : ℕ) (z : K) : K := z / z ^ (2 ^ r)

private theorem translate_pow (z : K) (r : ℕ) :
    (z + 1) ^ (2 ^ r) = z ^ (2 ^ r) + 1 := by
  simpa only [one_pow] using add_pow_char_pow z (1 : K) 2 r

/-- Rational derivative before clearing the denominator. -/
theorem derivative (r : ℕ) (z : K) (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    powerMap r (z+1) + powerMap r z =
      (z ^ (2 ^ r) + z) / ((z+1) ^ (2 ^ r) * z ^ (2 ^ r)) := by
  let d := 2 ^ r
  have hpow : (z+1)^d = z^d+1 := translate_pow z r
  have ha : (z+1)^d ≠ 0 := pow_ne_zero _ hz1
  have hb : z^d ≠ 0 := pow_ne_zero _ hz
  change (z+1)/(z+1)^d + z/z^d = (z^d+z)/((z+1)^d*z^d)
  apply (eq_div_iff (mul_ne_zero ha hb)).2
  calc
    ((z+1)/(z+1)^d + z/z^d)*((z+1)^d*z^d) =
      (z+1)*z^d + z*((z+1)^d) := by field_simp <;> ring
    _ = (z*z^d + z*z^d)+(z^d+z) := by rw [hpow]; ring
    _ = z^d+z := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Exact linearized equation on the complement of the two denominator zeros. -/
theorem derivative_eq_iff (r : ℕ) (z y : K) (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    powerMap r (z+1) + powerMap r z = y ↔
      y * z ^ (2 ^ (r+1)) + (y+1)*z^(2^r) + z = 0 := by
  rw [derivative r z hz hz1, div_eq_iff (mul_ne_zero (pow_ne_zero _ hz1) (pow_ne_zero _ hz))]
  rw [translate_pow]
  have hs : z^(2^(r+1)) = (z^(2^r))^2 := by rw [pow_succ, pow_mul]
  rw [hs]
  have hid : y*(z^(2^r))^2+(y+1)*z^(2^r)+z =
      (z^(2^r)+z) + (y*((z^(2^r)+1)*z^(2^r))) := by ring
  rw [hid, CharTwo.add_eq_zero]

/-- The entire true fibre over one, including both endpoints, is the fixed
set of the (r+1)-fold binary Frobenius. -/
theorem identity_fibre (r : ℕ) (z : K) :
    powerMap r (z+1) + powerMap r z = 1 ↔ z^(2^(r+1))=z := by
  by_cases hz : z=0
  · subst z
    simp [powerMap]
  by_cases hz1 : z+1=0
  · have h : z=(1 : K) := (CharTwo.add_eq_zero.mp hz1)
    subst z
    simp [powerMap, CharTwo.add_self_eq_zero]
  rw [derivative_eq_iff r z 1 hz hz1]
  simp only [one_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero, CharTwo.add_eq_zero]

#print axioms derivative
#print axioms derivative_eq_iff
#print axioms identity_fibre
end MathFleet.W104.NegativeMersenne
