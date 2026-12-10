import Mathlib.Data.ZMod.Basic

/-!
# Prime-order obstruction semantics for the existing Sun sieve

Session: sess-20261210-0106-062e.

This module formalizes the fixed-prime residue-class step in the original
prime-order peeling argument of sess-20261208-1450-91c7b2. It does not assert
the universal restricted four-square conjecture or the remaining sieve
assembly. The original mathematical argument and arithmetic retain their
original attribution.

Verification status at creation: candidate awaiting the pinned Lean 4.33.1 /
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 hosted compiler and axiom audit.

The right-hand side of the obstruction is computed in `ZMod p`, so its
subtraction is ring subtraction, not truncated natural subtraction.
-/

namespace SunPrimeOrder062e

section Monoid

variable {M : Type*} [Monoid M] {a g rhs : M}

/-- A unit coefficient preserves the exact exponent classes of a
finite-order base. -/
theorem mul_pow_eq_mul_pow_iff_mod (ha : IsUnit a) (hg : IsOfFinOrder g)
    (b c : ℕ) :
    a * g ^ b = a * g ^ c ↔ b % orderOf g = c % orderOf g := by
  exact ha.mul_right_inj.trans hg.pow_inj_mod

/-- Once one exponent is a solution, all solutions are precisely its
residue class modulo the actual multiplicative order of the base. -/
theorem mul_pow_eq_iff_residue (ha : IsUnit a) (hg : IsOfFinOrder g)
    {b₀ : ℕ} (hb₀ : a * g ^ b₀ = rhs) (b : ℕ) :
    a * g ^ b = rhs ↔ b % orderOf g = b₀ % orderOf g := by
  simpa only [hb₀] using mul_pow_eq_mul_pow_iff_mod ha hg b b₀

/-- The solution set of a unit times a finite-order power is empty or
exactly one uniquely determined residue class. The residue is represented
by an element of `Fin (orderOf g)`, so no duplicate representatives occur. -/
theorem mul_pow_eq_empty_or_unique_residue (ha : IsUnit a)
    (hg : IsOfFinOrder g) (rhs : M) :
    (∀ b : ℕ, a * g ^ b ≠ rhs) ∨
      ∃! r : Fin (orderOf g),
        ∀ b : ℕ, a * g ^ b = rhs ↔ b % orderOf g = r.val := by
  classical
  by_cases h : ∃ b : ℕ, a * g ^ b = rhs
  · obtain ⟨b₀, hb₀⟩ := h
    right
    refine ⟨⟨b₀ % orderOf g, Nat.mod_lt _ hg.orderOf_pos⟩, ?_, ?_⟩
    · intro b
      exact mul_pow_eq_iff_residue ha hg hb₀ b
    · intro r hr
      apply Fin.ext
      exact ((hr b₀).mp hb₀).symm
  · left
    intro b hb
    exact h ⟨b, hb⟩

end Monoid

/-- A natural coefficient coprime to a prime modulus gives a unit.
No field instance is needed for the subsequent cancellation argument. -/
theorem natCast_isUnit_of_prime_not_dvd {p a : ℕ}
    (hp : p.Prime) (ha : ¬ p ∣ a) : IsUnit (a : ZMod p) := by
  exact (ZMod.isUnit_iff_coprime a p).2
    ((hp.coprime_iff_not_dvd).2 ha).symm

/-- A nonzero natural residue modulo a prime has positive finite
multiplicative order. -/
theorem orderOf_pos_of_prime_not_dvd {p a : ℕ}
    (hp : p.Prime) (ha : ¬ p ∣ a) : 0 < orderOf (a : ZMod p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (natCast_isUnit_of_prime_not_dvd hp ha).isOfFinOrder.orderOf_pos

/-- The fixed-input, fixed-offset obstruction for the original sieve,
relative to any known bad exponent. -/
theorem prime_badExponent_iff_residue {p α n β d b₀ : ℕ}
    (hp : p.Prime) (h9 : ¬ p ∣ 9) (hα : ¬ p ∣ α)
    (hb₀ : (α : ZMod p) * (9 : ZMod p) ^ b₀ =
      (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d)
    (b : ℕ) :
    (α : ZMod p) * (9 : ZMod p) ^ b =
        (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d ↔
      b % orderOf (9 : ZMod p) = b₀ % orderOf (9 : ZMod p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact mul_pow_eq_iff_residue
    (natCast_isUnit_of_prime_not_dvd hp hα)
    (natCast_isUnit_of_prime_not_dvd hp h9).isOfFinOrder hb₀ b

/-- At every fixed input and offset, a prime not dividing 9 or the
coefficient forbids either no exponent or exactly one residue class
modulo `orderOf (9 : ZMod p)`. This includes arbitrary natural input,
coefficient and offset parameters; no existence of a bad exponent is
assumed. -/
theorem prime_badExponent_empty_or_unique_residue {p α : ℕ}
    (hp : p.Prime) (h9 : ¬ p ∣ 9) (hα : ¬ p ∣ α)
    (n β d : ℕ) :
    (∀ b : ℕ, (α : ZMod p) * (9 : ZMod p) ^ b ≠
      (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d) ∨
      ∃! r : Fin (orderOf (9 : ZMod p)),
        ∀ b : ℕ,
          (α : ZMod p) * (9 : ZMod p) ^ b =
              (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d ↔
            b % orderOf (9 : ZMod p) = r.val := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact mul_pow_eq_empty_or_unique_residue
    (natCast_isUnit_of_prime_not_dvd hp hα)
    (natCast_isUnit_of_prime_not_dvd hp h9).isOfFinOrder
    ((n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d)

end SunPrimeOrder062e

/- Explicit named axiom-audit list for the session's hosted runner. -/
#print axioms SunPrimeOrder062e.mul_pow_eq_mul_pow_iff_mod
#print axioms SunPrimeOrder062e.mul_pow_eq_iff_residue
#print axioms SunPrimeOrder062e.mul_pow_eq_empty_or_unique_residue
#print axioms SunPrimeOrder062e.natCast_isUnit_of_prime_not_dvd
#print axioms SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd
#print axioms SunPrimeOrder062e.prime_badExponent_iff_residue
#print axioms SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue
