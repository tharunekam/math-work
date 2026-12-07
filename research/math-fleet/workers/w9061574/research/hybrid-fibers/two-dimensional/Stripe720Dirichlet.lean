import Mathlib.NumberTheory.LSeries.PrimesInAP
import Stripe720Residual

namespace Erdos203Work.Stripe720Residual

/-- Dirichlet on the progression's actual natural-number parameter. -/
theorem primes_at_arbitrarily_large_parameters {a b : ℕ} (hb : b ≠ 0)
    (hc : Nat.Coprime a b) (B : ℕ) : ∃ t > B, Nat.Prime (a + b * t) := by
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (a + b * B) hb hc
  have hap : a ≤ p := by omega
  obtain ⟨t, ht⟩ := hmod.symm.dvd'
  have heq : p = a + b * t := by omega
  refine ⟨t, ?_, ?_⟩
  · by_contra! h
    have hle := Nat.mul_le_mul_left b h
    omega
  · rw [← heq]
    exact hprime

/-- The fixed exponent pair is prime for arbitrarily large members of the
413-digit progression that certifies the whole-column coverage result. -/
theorem arbitrarily_large_exception (B : ℕ) :
    ∃ t > B, Nat.Prime (1 + factor * (multiplier + modulus * t)) := by
  have hf : factor ≠ 0 := by
    unfold factor
    exact mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
  have hm : modulus ≠ 0 := by decide
  obtain ⟨t, ht, hp⟩ := primes_at_arbitrarily_large_parameters
    (a := 1 + factor * multiplier) (b := factor * modulus)
    (mul_ne_zero hf hm) uncovered_coprime B
  exact ⟨t, ht, by simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hp⟩

end Erdos203Work.Stripe720Residual
