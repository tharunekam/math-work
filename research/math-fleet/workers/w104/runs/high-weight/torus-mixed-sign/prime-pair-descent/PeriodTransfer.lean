import Mathlib

namespace MathFleet.W104.PrimePairPeriod

/-- A finite certificate at one exponent transfers to its entire residue
class on inputs with multiplicative periods dividing L. -/
theorem pow_eq_pow_mod_period {M : Type*} [Monoid M] (x : M) (L d : ℕ)
    (h : x ^ L = 1) : x ^ d = x ^ (d % L) := by
  calc
    x ^ d = x ^ (d % L + L * (d / L)) := by rw [Nat.mod_add_div]
    _ = x ^ (d % L) := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_eq_of_same_residue {M : Type*} [Monoid M] (x : M) (L d e : ℕ)
    (h : x ^ L = 1) (he : d % L = e % L) : x ^ d = x ^ e := by
  rw [pow_eq_pow_mod_period x L d h, pow_eq_pow_mod_period x L e h, he]

theorem derivative_eq_of_period {K : Type*} [Semiring K] (x : K) (L d e : ℕ)
    (h : x ^ L = 1) (h' : (x+1) ^ L = 1) (he : d % L = e % L) :
    x ^ d + (x+1) ^ d = x ^ e + (x+1) ^ e := by
  rw [pow_eq_of_same_residue x L d e h he,
      pow_eq_of_same_residue (x+1) L d e h' he]

end MathFleet.W104.PrimePairPeriod
