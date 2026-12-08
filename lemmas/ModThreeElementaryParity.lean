module
prelude
public import ModThreeElementary
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
public import Init.RCases
public import Init.ByCases

public section

namespace ModThreeElementaryParity

private theorem pow_residue (x k : Nat) (hx : x % 3 = 2) :
    x ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hx]
    by_cases he : k % 2 = 0
    · rw [if_pos he, if_neg (by omega)]
    · rw [if_neg he, if_pos (by omega)]

/-- After removing the displayed powers of two and 53, the congruence
class of the cofactor is determined by the parity of their exponent sum. -/
theorem cofactor_residue {p a b M : Nat} (hp : p % 3 = 1)
    (fac : p + 1 = 2 ^ a * 53 ^ b * M) :
    M % 3 = if (a + b) % 2 = 0 then 2 else 1 := by
  have h : (2 ^ a * 53 ^ b * M) % 3 = 2 := by rw [← fac]; omega
  rw [Nat.mul_mod, Nat.mul_mod (2^a) (53^b), pow_residue 2 a (by decide),
    pow_residue 53 b (by decide)] at h
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    simp only [ha, hb, if_true, if_false] at h <;> split <;> omega

/-- An even exponent sum produces an actual prime divisor of the cofactor
in the nontrivial unit class modulo three. -/
theorem even_forces_prime {p a b M : Nat} (hp : p % 3 = 1)
    (fac : p + 1 = 2 ^ a * 53 ^ b * M) (he : (a+b) % 2 = 0) :
    ∃ r : Nat, ModThreeElementary.IsPrime r ∧ r ∣ M ∧ r % 3 = 2 :=
  ModThreeElementary.exists_prime_two M (by rw [cofactor_residue hp fac, if_pos he])

/-- When the displayed cofactor has no prime divisor congruent to two
modulo three, the exponent sum is odd. -/
theorem odd_of_clean_cofactor {p a b M : Nat} (hp : p % 3 = 1)
    (fac : p + 1 = 2 ^ a * 53 ^ b * M)
    (clean : ∀ r, ModThreeElementary.IsPrime r → r ∣ M → r % 3 ≠ 2) :
    (a+b) % 2 = 1 := by
  by_cases he : (a+b) % 2 = 0
  · obtain ⟨r, hr, hd, h2⟩ := even_forces_prime hp fac he
    exact False.elim (clean r hr hd h2)
  · omega

/-- A seed whose successor contains exactly one displayed factor of two
therefore uses an even exponent of 53 if its remaining prime divisors
avoid the residue two. -/
theorem even_exponent_at_single_two {p b M : Nat} (hp : p % 3 = 1)
    (fac : p + 1 = 2 * 53 ^ b * M)
    (clean : ∀ r, ModThreeElementary.IsPrime r → r ∣ M → r % 3 ≠ 2) :
    b % 2 = 0 := by
  have h := odd_of_clean_cofactor (a := 1) hp fac clean
  omega

end ModThreeElementaryParity
