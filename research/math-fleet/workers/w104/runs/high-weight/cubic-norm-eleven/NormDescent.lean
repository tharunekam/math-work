import Mathlib

namespace MathFleet.W104.CubicNormDescent

/-- Period three reduces the norm exponent on a subfield. -/
theorem pow_mod_three {R : Type*} [CommSemiring R] (x : R)
    (hx : x ^ 3 = 1) (t : ℕ) : x ^ t = x ^ (t % 3) := by
  calc
    x ^ t = x ^ (t % 3 + 3 * (t / 3)) :=
      congrArg (fun z : ℕ => x ^ z) (Nat.mod_add_div t 3).symm
    _ = x ^ (t % 3) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

theorem norm_sum_descent {R : Type*} [CommSemiring R] (x : R)
    (hx : x ^ 3 = 1) (t : ℕ) (ht : t % 3 = 1 ∨ t % 3 = 2) :
    1 + x ^ t + (x ^ t) ^ 2 = 1 + x + x ^ 2 := by
  rw [pow_mod_three x hx t]
  rcases ht with h | h
  · rw [h, pow_one]
  · rw [h]
    have h4 : (x ^ 2) ^ 2 = x := by
      calc
        (x ^ 2) ^ 2 = x ^ (3 + 1) := by ring
        _ = x := by rw [pow_add, hx, one_mul, pow_one]
    rw [h4]
    ac_rfl

/-- Transport six distinct derivative inputs through an injective field homomorphism,
    under the power restriction identity. -/
theorem lift_six {K F : Type*} [Field K] [Field F] (f : K →+* F)
    (d e : ℕ) (hp : ∀ z : K, f z ^ d = f (z ^ e))
    (xs : Fin 6 → K) (hi : Function.Injective xs) (y : K)
    (hc : ∀ i, (xs i) ^ e + (xs i + 1) ^ e = y) :
    ∃ zs : Fin 6 → F, Function.Injective zs ∧
      ∀ i, (zs i) ^ d + (zs i + 1) ^ d = f y := by
  refine ⟨fun i => f (xs i), f.injective.comp hi, ?_⟩
  intro i
  change f (xs i) ^ d + (f (xs i) + 1) ^ d = f y
  have ha := hp (xs i)
  have hb := hp (xs i + 1)
  rw [map_add, map_one] at hb
  rw [ha, hb, ← map_add, hc i]

#print axioms pow_mod_three
#print axioms norm_sum_descent
#print axioms lift_six

end MathFleet.W104.CubicNormDescent
